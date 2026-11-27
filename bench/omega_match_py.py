#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Reference Python 3 Limit Order Book & Clearing Engine
# Bit-for-bit identical workload, matching, clearing, conservation, and FIPS 180-4 SHA-256 chain
# as om/core.om and bench/omega_match_c.c.

import hashlib
import struct
import time

PMIN = 10000
PMAX = 14095
NLVL = 4096
EMPTYLVL = 4096
MAXORD = 262144
MAXLOTS = 1000000
NTR = 64
INITCASH = 100000000000
MAXSHORT = 500000
MASK64 = 0xFFFFFFFFFFFFFFFF
MASK32 = 0xFFFFFFFF


def wk_gen(n: int, seed: int):
    rng = seed & MASK64
    mid = 12000
    nxid = 1
    oid_tid = [0] * (n + 16)
    wk = []
    for i in range(n):
        rng = (rng + 0x9E3779B97F4A7C15) & MASK64
        z = ((rng ^ (rng >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        r1 = z ^ (z >> 31)

        rng = (rng + 0x9E3779B97F4A7C15) & MASK64
        z = ((rng ^ (rng >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        r2 = z ^ (z >> 31)

        if (i & 7) == 0:
            st = r1 % 5
            if st < 2:
                mid -= 2 - st
            else:
                mid += st - 2
            if mid < 10500:
                mid = 10500
            if mid > 13500:
                mid = 13500

        if nxid > 32 and ((r1 >> 8) % 100) < 35:
            win = min(nxid - 1, 512)
            toid = (nxid - 1) - (r2 % win)
            tid = oid_tid[toid]
            wk.append((2, 0, tid, toid, 0, 0))
        else:
            oid = nxid
            nxid += 1
            tid = r2 & 63
            oid_tid[oid] = tid
            side = (r2 >> 6) & 1
            lots = 1 + ((r2 >> 7) % 50)
            bkt = (r2 >> 16) % 100
            if bkt < 70:
                off = 1 + ((r2 >> 24) % 15)
                px = (mid - off) if side == 0 else (mid + off)
            else:
                off = (r2 >> 24) % 6
                px = ((mid + off) - 2) if side == 0 else ((mid + 2) - off)
            if px < PMIN:
                px = PMIN
            if px > PMAX:
                px = PMAX
            wk.append((1, side, tid, oid, px, lots))
    return wk


class MatchEngine:
    def __init__(self, n: int):
        self.ord_prv = [0] * (n + 16)
        self.ord_nxt = [0] * (n + 16)
        self.ord_lots = [0] * (n + 16)
        self.ord_meta = [0] * (n + 16)
        self.bid_head = [0] * NLVL
        self.bid_tail = [0] * NLVL
        self.ask_head = [0] * NLVL
        self.ask_tail = [0] * NLVL
        self.bid_mask = [0] * 64
        self.ask_mask = [0] * 64
        self.bid_top = 0
        self.ask_top = 0
        self.best_bid = EMPTYLVL
        self.best_ask = EMPTYLVL
        self.cash = [INITCASH] * NTR
        self.res_cash = [0] * NTR
        self.pos = [0] * NTR
        self.res_sell = [0] * NTR
        self.delta_m = [0] * NTR
        self.fills = [0] * NTR
        self.vol = [0] * NTR
        self.rejects = [0] * NTR
        self.seq = 0
        self.fill_cnt = 0
        self.fill_vol = 0
        self.fill_notional = 0
        self.tdig_lo = 0xCBF29CE484222325
        self.tdig_hi = 0x84222325CBF29CE4
        self.last_px = 12000
        self.acc_cnt = 0
        self.rej_cnt = 0
        self.cxl_ok = 0
        self.cxl_miss = 0
        self.sha_h = b"\x00" * 32

    def _msha_step(self, w8: int, w9: int, w10: int, w11: int, w12: int):
        msg = self.sha_h + struct.pack(">5I", w8 & MASK32, w9 & MASK32, w10 & MASK32, w11 & MASK32, w12 & MASK32)
        self.sha_h = hashlib.sha256(msg).digest()

    def _recalc_best_bid(self):
        top = self.bid_top
        if top == 0:
            self.best_bid = EMPTYLVL
            return
        w = top.bit_length() - 1
        b = self.bid_mask[w].bit_length() - 1
        self.best_bid = (w << 6) | b

    def _recalc_best_ask(self):
        top = self.ask_top
        if top == 0:
            self.best_ask = EMPTYLVL
            return
        w = (top & -top).bit_length() - 1
        m = self.ask_mask[w]
        b = (m & -m).bit_length() - 1
        self.best_ask = (w << 6) | b

    def _rec_fill(self, boid: int, soid: int, epx: int, flots: int):
        fcnt = self.fill_cnt + 1
        self.fill_cnt = fcnt
        self.fill_vol += flots
        self.fill_notional += epx * flots
        self.last_px = epx
        lo = self.tdig_lo
        k = lo ^ (((boid << 32) ^ soid) & MASK64)
        k = ((k ^ (k >> 30)) * 0x9E3779B97F4A7C15) & MASK64
        k = k ^ (((epx << 32) ^ flots) & MASK64)
        lo = ((k ^ (k >> 27)) * 0xBF58476D1CE4E5B9) & MASK64
        self.tdig_lo = lo
        self.tdig_hi = (self.tdig_hi ^ ((lo + ((fcnt * 0x9E3779B97F4A7C15) & MASK64)) & MASK64)) & MASK64

    def _push_bid(self, lvl: int, oid: int):
        tl = self.bid_tail[lvl]
        self.ord_prv[oid] = tl
        self.ord_nxt[oid] = 0
        if tl == 0:
            self.bid_head[lvl] = oid
            self.bid_tail[lvl] = oid
            w, b = lvl >> 6, lvl & 63
            self.bid_mask[w] |= 1 << b
            self.bid_top |= 1 << w
            if self.best_bid == EMPTYLVL or lvl > self.best_bid:
                self.best_bid = lvl
        else:
            self.ord_nxt[tl] = oid
            self.bid_tail[lvl] = oid

    def _push_ask(self, lvl: int, oid: int):
        tl = self.ask_tail[lvl]
        self.ord_prv[oid] = tl
        self.ord_nxt[oid] = 0
        if tl == 0:
            self.ask_head[lvl] = oid
            self.ask_tail[lvl] = oid
            w, b = lvl >> 6, lvl & 63
            self.ask_mask[w] |= 1 << b
            self.ask_top |= 1 << w
            if self.best_ask == EMPTYLVL or lvl < self.best_ask:
                self.best_ask = lvl
        else:
            self.ord_nxt[tl] = oid
            self.ask_tail[lvl] = oid

    def _pop_bid_head(self, lvl: int):
        hd = self.bid_head[lvl]
        nx = self.ord_nxt[hd]
        self.ord_lots[hd] = 0
        self.ord_meta[hd] = 0
        self.bid_head[lvl] = nx
        if nx == 0:
            self.bid_tail[lvl] = 0
            w, b = lvl >> 6, lvl & 63
            m = self.bid_mask[w] & ~(1 << b)
            self.bid_mask[w] = m
            if m == 0:
                self.bid_top &= ~(1 << w)
            if lvl == self.best_bid:
                self._recalc_best_bid()
        else:
            self.ord_prv[nx] = 0

    def _pop_ask_head(self, lvl: int):
        hd = self.ask_head[lvl]
        nx = self.ord_nxt[hd]
        self.ord_lots[hd] = 0
        self.ord_meta[hd] = 0
        self.ask_head[lvl] = nx
        if nx == 0:
            self.ask_tail[lvl] = 0
            w, b = lvl >> 6, lvl & 63
            m = self.ask_mask[w] & ~(1 << b)
            self.ask_mask[w] = m
            if m == 0:
                self.ask_top &= ~(1 << w)
            if lvl == self.best_ask:
                self._recalc_best_ask()
        else:
            self.ord_prv[nx] = 0

    def event(self, op: int, side: int, tid: int, oid: int, px: int, lots: int, proof: bool) -> int:
        self.seq += 1
        if proof:
            emeta = (op << 24) | (side << 16) | tid
            self._msha_step(self.seq, emeta, oid, px, lots)
        if op == 1:
            if px < PMIN or px > PMAX or lots <= 0 or lots > MAXLOTS or tid >= NTR or oid <= 0 or oid >= MAXORD or (self.ord_meta[oid] >> 31):
                self.rej_cnt += 1
                return 1
            lvl = px - PMIN
            if side == 0:
                need = px * lots
                if self.res_cash[tid] + need > self.cash[tid]:
                    self.rej_cnt += 1
                    self.rejects[tid] += 1
                    return 2
                rlots = lots
                while rlots > 0 and self.best_ask < EMPTYLVL and self.best_ask <= lvl:
                    ba = self.best_ask
                    moid = self.ask_head[ba]
                    mlots = self.ord_lots[moid]
                    mtid = (self.ord_meta[moid] >> 16) & 0x3FFF
                    flots = rlots if rlots < mlots else mlots
                    epx = ba + PMIN
                    notl = epx * flots
                    self.cash[tid] -= notl
                    self.pos[tid] += flots
                    self.delta_m[tid] += notl
                    self.fills[tid] += 1
                    self.vol[tid] += flots
                    self.cash[mtid] += notl
                    self.pos[mtid] -= flots
                    self.res_sell[mtid] -= flots
                    self.delta_m[mtid] -= notl
                    self.fills[mtid] += 1
                    self.vol[mtid] += flots
                    self._rec_fill(oid, moid, epx, flots)
                    if flots == mlots:
                        self._pop_ask_head(ba)
                    else:
                        self.ord_lots[moid] = mlots - flots
                    rlots -= flots
                if rlots > 0:
                    self.res_cash[tid] += px * rlots
                    self.ord_lots[oid] = rlots
                    self.ord_meta[oid] = 0x80000000 | (tid << 16) | lvl
                    self._push_bid(lvl, oid)
                self.acc_cnt += 1
                return 0
            else:
                wpos = self.pos[tid] - self.res_sell[tid] - lots
                if wpos < -MAXSHORT:
                    self.rej_cnt += 1
                    self.rejects[tid] += 1
                    return 2
                if wpos < 0:
                    sneed = ((-wpos) * px) // 2
                    if self.cash[tid] - self.res_cash[tid] < sneed:
                        self.rej_cnt += 1
                        self.rejects[tid] += 1
                        return 2
                rlots = lots
                while rlots > 0 and self.best_bid < EMPTYLVL and self.best_bid >= lvl:
                    bb = self.best_bid
                    moid = self.bid_head[bb]
                    mlots = self.ord_lots[moid]
                    mtid = (self.ord_meta[moid] >> 16) & 0x3FFF
                    flots = rlots if rlots < mlots else mlots
                    epx = bb + PMIN
                    notl = epx * flots
                    self.cash[mtid] -= notl
                    self.res_cash[mtid] -= notl
                    self.pos[mtid] += flots
                    self.delta_m[mtid] += notl
                    self.fills[mtid] += 1
                    self.vol[mtid] += flots
                    self.cash[tid] += notl
                    self.pos[tid] -= flots
                    self.delta_m[tid] -= notl
                    self.fills[tid] += 1
                    self.vol[tid] += flots
                    self._rec_fill(moid, oid, epx, flots)
                    if flots == mlots:
                        self._pop_bid_head(bb)
                    else:
                        self.ord_lots[moid] = mlots - flots
                    rlots -= flots
                if rlots > 0:
                    self.res_sell[tid] += rlots
                    self.ord_lots[oid] = rlots
                    self.ord_meta[oid] = 0xC0000000 | (tid << 16) | lvl
                    self._push_ask(lvl, oid)
                self.acc_cnt += 1
                return 0
        elif op == 2:
            if oid <= 0 or oid >= MAXORD:
                self.cxl_miss += 1
                return 3
            meta = self.ord_meta[oid]
            if (meta >> 31) == 0 or ((meta >> 16) & 0x3FFF) != tid:
                self.cxl_miss += 1
                return 3
            rlots = self.ord_lots[oid]
            lvl = meta & 0xFFF
            side = (meta >> 30) & 1
            pr = self.ord_prv[oid]
            nx = self.ord_nxt[oid]
            if side == 0:
                if pr == 0:
                    self.bid_head[lvl] = nx
                else:
                    self.ord_nxt[pr] = nx
                if nx == 0:
                    self.bid_tail[lvl] = pr
                else:
                    self.ord_prv[nx] = pr
                self.ord_prv[oid] = self.ord_nxt[oid] = self.ord_lots[oid] = self.ord_meta[oid] = 0
                if self.bid_head[lvl] == 0:
                    w, b = lvl >> 6, lvl & 63
                    m = self.bid_mask[w] & ~(1 << b)
                    self.bid_mask[w] = m
                    if m == 0:
                        self.bid_top &= ~(1 << w)
                    if lvl == self.best_bid:
                        self._recalc_best_bid()
                self.res_cash[tid] -= (lvl + PMIN) * rlots
            else:
                if pr == 0:
                    self.ask_head[lvl] = nx
                else:
                    self.ord_nxt[pr] = nx
                if nx == 0:
                    self.ask_tail[lvl] = pr
                else:
                    self.ord_prv[nx] = pr
                self.ord_prv[oid] = self.ord_nxt[oid] = self.ord_lots[oid] = self.ord_meta[oid] = 0
                if self.ask_head[lvl] == 0:
                    w, b = lvl >> 6, lvl & 63
                    m = self.ask_mask[w] & ~(1 << b)
                    self.ask_mask[w] = m
                    if m == 0:
                        self.ask_top &= ~(1 << w)
                    if lvl == self.best_ask:
                        self._recalc_best_ask()
                self.res_sell[tid] -= rlots
            self.cxl_ok += 1
            return 0
        self.rej_cnt += 1
        return 1

    def check_conserve(self) -> int:
        sc = sp = sd = 0
        for t in range(NTR):
            c, rc, p, rs, dm = self.cash[t], self.res_cash[t], self.pos[t], self.res_sell[t], self.delta_m[t]
            if rc < 0:
                return 1
            if rc > c:
                return 2
            if rs < 0:
                return 3
            if c + dm != INITCASH:
                return 4
            sc += c
            sp += p
            sd += dm
        if sc != NTR * INITCASH:
            return 5
        if sp != 0:
            return 6
        if sd != 0:
            return 7
        if self.best_bid < EMPTYLVL and self.best_ask < EMPTYLVL and self.best_bid >= self.best_ask:
            return 8
        return 0

    def settle_hash(self) -> str:
        def hpair(tag: int, a: int, b: int):
            ua = a & MASK64
            ub = b & MASK64
            self._msha_step(tag, (ua >> 32) & MASK32, ua & MASK32, (ub >> 32) & MASK32, ub & MASK32)
        for t in range(NTR):
            hpair(0x1000 + t, self.cash[t], self.res_cash[t])
            hpair(0x2000 + t, self.pos[t], self.res_sell[t])
            hpair(0x3000 + t, self.delta_m[t], self.vol[t])
        hpair(0x4000, self.fill_cnt, self.fill_vol)
        hpair(0x4001, self.fill_notional, self.tdig_lo)
        hpair(0x4002, self.tdig_hi, self.best_bid)
        hpair(0x4003, self.best_ask, self.acc_cnt)
        hpair(0x4004, self.rej_cnt, self.cxl_ok)
        return self.sha_h.hex()


def pct(sorted_vals, num, den):
    idx = (len(sorted_vals) * num) // den
    if idx >= len(sorted_vals):
        idx = len(sorted_vals) - 1
    return sorted_vals[idx]


def bench_mode(wk, proof: bool, label: str, trials: int):
    n = len(wk)
    best_ns = 1 << 62
    last_eng = None
    for tr in range(trials):
        eng = MatchEngine(n)
        t0 = time.monotonic_ns()
        for op, side, tid, oid, px, lots in wk:
            eng.event(op, side, tid, oid, px, lots, proof)
        t1 = time.monotonic_ns()
        dt = t1 - t0
        if dt < best_ns:
            best_ns = dt
        last_eng = eng
        print(f"TRIAL={tr} {dt}")
    print(f"MODE={label} orders={n} total_ns={best_ns} mean_ns={best_ns // n} ops_sec={(n * 1000000000) // best_ns}")
    print(
        f"fills={last_eng.fill_cnt} vol={last_eng.fill_vol} notional={last_eng.fill_notional} "
        f"acc={last_eng.acc_cnt} rej={last_eng.rej_cnt} cxl_ok={last_eng.cxl_ok} cxl_miss={last_eng.cxl_miss} "
        f"best_bid={last_eng.best_bid} best_ask={last_eng.best_ask}"
    )
    print(f"trade_digest={last_eng.tdig_hi:016x}{last_eng.tdig_lo:016x} conserve_rc={last_eng.check_conserve()}")
    print(f"order_chain_sha256={last_eng.sha_h.hex()}")
    print(f"settle_root_sha256={last_eng.settle_hash()}")

    # Batch-64 latency
    eng = MatchEngine(n)
    b64 = []
    for b in range(n // 64):
        base = b * 64
        t0 = time.monotonic_ns()
        for j in range(64):
            op, side, tid, oid, px, lots = wk[base + j]
            eng.event(op, side, tid, oid, px, lots, proof)
        t1 = time.monotonic_ns()
        b64.append((t1 - t0) // 64)
    b64.sort()
    print(f"b64_p50_ns={pct(b64, 500, 1000)} b64_p99_ns={pct(b64, 990, 1000)} b64_p999_ns={pct(b64, 999, 1000)} b64_max_ns={b64[-1]}")

    # Raw per-order latency
    eng = MatchEngine(n)
    raw1 = []
    for op, side, tid, oid, px, lots in wk:
        t0 = time.monotonic_ns()
        eng.event(op, side, tid, oid, px, lots, proof)
        t1 = time.monotonic_ns()
        raw1.append(t1 - t0)
    raw1.sort()
    print(f"raw1_p50_ns={pct(raw1, 500, 1000)} raw1_p99_ns={pct(raw1, 990, 1000)} raw1_p999_ns={pct(raw1, 999, 1000)} raw1_max_ns={raw1[-1]}")


def main():
    n = 100000
    seed = 0x4F4D454741323032
    print("OMEGA_MATCH_V1 engine=python3")
    wk = wk_gen(n, seed)
    t0 = time.monotonic_ns()
    s = 0
    for _ in range(10000):
        s += time.monotonic_ns() & 1
    t1 = time.monotonic_ns()
    print(f"CLOCK_FLOOR_NS={(t1 - t0) // 10000}")
    bench_mode(wk, False, "FAST_PURE_MATCH", 3)
    bench_mode(wk, True, "PROOF_SHA256_HASHLIB", 3)


if __name__ == "__main__":
    main()
