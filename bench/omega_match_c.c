// SPDX-License-Identifier: Apache-2.0
// Reference C11 Limit Order Book & Clearing Engine (gcc -O3 -mcpu=native)
// Bit-for-bit identical algorithm, workload, conservation checks, and FIPS 180-4 SHA-256 chain
// as om/core.om for fair head-to-head benchmarking on DGX Spark Cortex-X925 (CPU 5).
//
// Supports 3 SHA-256 modes:
//   - Mode 0: FAST_PURE_MATCH (no per-order SHA-256)
//   - Mode 1: PROOF_SHA256_OPENSSL (OpenSSL libcrypto SHA256 — uses ARMv8 crypto extensions)
//   - Mode 2: PROOF_SHA256_SW (portable scalar C SHA-256 — apples-to-apples ISA comparison vs OM-2)

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <openssl/sha.h>

#define PMIN       10000ULL
#define PMAX       14095ULL
#define NLVL       4096ULL
#define EMPTYLVL   4096ULL
#define MAXORD     262144ULL
#define MAXLOTS    1000000ULL
#define NTR        64ULL
#define INITCASH   100000000000LL
#define MAXSHORT   500000LL
#define WKMAX      200000ULL
#define HISTMAX    16384ULL

static uint32_t ord_slab[MAXORD * 4];
static uint32_t lvl_slab[NLVL * 4];
static int64_t  tr_slab[NTR * 8];
static uint64_t mask_slab[160];
static uint32_t sha_h[8];
static uint32_t wk_ord[WKMAX * 4];
static uint8_t  oid_tid[MAXORD];
static uint32_t lat_hist[HISTMAX];
static uint64_t lat_cnt, lat_max, lat_sum, lat_ovf;
static uint64_t rng_st;

static const uint32_t SHA_K[64] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
    0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
    0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
    0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
    0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
    0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};

static inline uint64_t monons_c(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline uint32_t rotr32(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32u - n));
}

// Portable scalar C FIPS 180-4 single-block 52-byte SHA-256 (apples-to-apples ISA vs OM-2, unrolled)
static void msha_step_sw(uint32_t w8, uint32_t w9, uint32_t w10, uint32_t w11, uint32_t w12) {
    uint32_t w[64];
    for (int i = 0; i < 8; i++) w[i] = sha_h[i];
    w[8]  = w8;
    w[9]  = w9;
    w[10] = w10;
    w[11] = w11;
    w[12] = w12;
    w[13] = 0x80000000u;
    w[14] = 0u;
    w[15] = 416u;
    #pragma GCC unroll 48
    for (int i = 0; i < 48; i++) {
        uint32_t x = w[i + 1];
        uint32_t y = w[i + 14];
        uint32_t s0 = rotr32(x, 7) ^ rotr32(x, 18) ^ (x >> 3);
        uint32_t s1 = rotr32(y, 17) ^ rotr32(y, 19) ^ (y >> 10);
        w[i + 16] = w[i] + s0 + w[i + 9] + s1;
    }
    uint32_t a = 0x6a09e667u, b = 0xbb67ae85u, c = 0x3c6ef372u, d = 0xa54ff53au;
    uint32_t e = 0x510e527fu, f = 0x9b05688cu, g = 0x1f83d9abu, h = 0x5be0cd19u;
    #pragma GCC unroll 64
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = g ^ (e & (f ^ g));
        uint32_t t1 = h + S1 + ch + SHA_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) | (c & (a | b));
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    sha_h[0] = 0x6a09e667u + a;
    sha_h[1] = 0xbb67ae85u + b;
    sha_h[2] = 0x3c6ef372u + c;
    sha_h[3] = 0xa54ff53au + d;
    sha_h[4] = 0x510e527fu + e;
    sha_h[5] = 0x9b05688cu + f;
    sha_h[6] = 0x1f83d9abu + g;
    sha_h[7] = 0x5be0cd19u + h;
}

static inline void put_be32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v >> 24);
    p[1] = (uint8_t)(v >> 16);
    p[2] = (uint8_t)(v >> 8);
    p[3] = (uint8_t)(v);
}

static inline uint32_t get_be32(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

// OpenSSL SHA-256 (hardware ARMv8 SHA2 instructions on Cortex-X925)
static void msha_step_openssl(uint32_t w8, uint32_t w9, uint32_t w10, uint32_t w11, uint32_t w12) {
    uint8_t buf[52];
    uint8_t dig[32];
    for (int i = 0; i < 8; i++) put_be32(buf + i * 4, sha_h[i]);
    put_be32(buf + 32, w8);
    put_be32(buf + 36, w9);
    put_be32(buf + 40, w10);
    put_be32(buf + 44, w11);
    put_be32(buf + 48, w12);
    SHA256(buf, 52, dig);
    for (int i = 0; i < 8; i++) sha_h[i] = get_be32(dig + i * 4);
}

static inline uint64_t msb64(uint64_t m) { return (uint64_t)(63 - __builtin_clzll(m)); }
static inline uint64_t lsb64(uint64_t m) { return (uint64_t)__builtin_ctzll(m); }

static inline void set_bid_bit(uint64_t lvl) {
    uint64_t w = lvl >> 6, b = lvl & 63ULL;
    mask_slab[w] |= (1ULL << b);
    mask_slab[128] |= (1ULL << w);
}

static inline void clr_bid_bit(uint64_t lvl) {
    uint64_t w = lvl >> 6, b = lvl & 63ULL;
    uint64_t m = mask_slab[w] & ~(1ULL << b);
    mask_slab[w] = m;
    if (m == 0) mask_slab[128] &= ~(1ULL << w);
}

static inline void set_ask_bit(uint64_t lvl) {
    uint64_t w = lvl >> 6, b = lvl & 63ULL;
    mask_slab[64 + w] |= (1ULL << b);
    mask_slab[129] |= (1ULL << w);
}

static inline void clr_ask_bit(uint64_t lvl) {
    uint64_t w = lvl >> 6, b = lvl & 63ULL;
    uint64_t m = mask_slab[64 + w] & ~(1ULL << b);
    mask_slab[64 + w] = m;
    if (m == 0) mask_slab[129] &= ~(1ULL << w);
}

static inline void recalc_best_bid(void) {
    uint64_t top = mask_slab[128];
    if (top == 0) { mask_slab[130] = EMPTYLVL; return; }
    uint64_t w = msb64(top);
    uint64_t b = msb64(mask_slab[w]);
    mask_slab[130] = (w << 6) | b;
}

static inline void recalc_best_ask(void) {
    uint64_t top = mask_slab[129];
    if (top == 0) { mask_slab[131] = EMPTYLVL; return; }
    uint64_t w = lsb64(top);
    uint64_t b = lsb64(mask_slab[64 + w]);
    mask_slab[131] = (w << 6) | b;
}

static inline void push_bid(uint64_t lvl, uint32_t oid) {
    uint64_t lb = lvl << 2, ob = (uint64_t)oid << 2;
    uint32_t tl = lvl_slab[lb + 1];
    ord_slab[ob] = tl;
    ord_slab[ob + 1] = 0;
    if (tl == 0) {
        lvl_slab[lb] = oid;
        lvl_slab[lb + 1] = oid;
        set_bid_bit(lvl);
        uint64_t bb = mask_slab[130];
        if (bb == EMPTYLVL || lvl > bb) mask_slab[130] = lvl;
    } else {
        ord_slab[((uint64_t)tl << 2) + 1] = oid;
        lvl_slab[lb + 1] = oid;
    }
}

static inline void push_ask(uint64_t lvl, uint32_t oid) {
    uint64_t lb = lvl << 2, ob = (uint64_t)oid << 2;
    uint32_t tl = lvl_slab[lb + 3];
    ord_slab[ob] = tl;
    ord_slab[ob + 1] = 0;
    if (tl == 0) {
        lvl_slab[lb + 2] = oid;
        lvl_slab[lb + 3] = oid;
        set_ask_bit(lvl);
        uint64_t ba = mask_slab[131];
        if (ba == EMPTYLVL || lvl < ba) mask_slab[131] = lvl;
    } else {
        ord_slab[((uint64_t)tl << 2) + 1] = oid;
        lvl_slab[lb + 3] = oid;
    }
}

static inline void pop_bid_head(uint64_t lvl) {
    uint64_t lb = lvl << 2;
    uint32_t hd = lvl_slab[lb];
    uint64_t ob = (uint64_t)hd << 2;
    uint32_t nx = ord_slab[ob + 1];
    ord_slab[ob + 2] = 0;
    ord_slab[ob + 3] = 0;
    lvl_slab[lb] = nx;
    if (nx == 0) {
        lvl_slab[lb + 1] = 0;
        clr_bid_bit(lvl);
        if (lvl == mask_slab[130]) recalc_best_bid();
    } else {
        ord_slab[(uint64_t)nx << 2] = 0;
    }
}

static inline void pop_ask_head(uint64_t lvl) {
    uint64_t lb = lvl << 2;
    uint32_t hd = lvl_slab[lb + 2];
    uint64_t ob = (uint64_t)hd << 2;
    uint32_t nx = ord_slab[ob + 1];
    ord_slab[ob + 2] = 0;
    ord_slab[ob + 3] = 0;
    lvl_slab[lb + 2] = nx;
    if (nx == 0) {
        lvl_slab[lb + 3] = 0;
        clr_ask_bit(lvl);
        if (lvl == mask_slab[131]) recalc_best_ask();
    } else {
        ord_slab[(uint64_t)nx << 2] = 0;
    }
}

static inline void unlink_bid(uint64_t lvl, uint32_t oid) {
    uint64_t lb = lvl << 2, ob = (uint64_t)oid << 2;
    uint32_t pr = ord_slab[ob], nx = ord_slab[ob + 1];
    if (pr == 0) lvl_slab[lb] = nx;
    else ord_slab[((uint64_t)pr << 2) + 1] = nx;
    if (nx == 0) lvl_slab[lb + 1] = pr;
    else ord_slab[(uint64_t)nx << 2] = pr;
    ord_slab[ob] = 0; ord_slab[ob + 1] = 0; ord_slab[ob + 2] = 0; ord_slab[ob + 3] = 0;
    if (lvl_slab[lb] == 0) {
        clr_bid_bit(lvl);
        if (lvl == mask_slab[130]) recalc_best_bid();
    }
}

static inline void unlink_ask(uint64_t lvl, uint32_t oid) {
    uint64_t lb = lvl << 2, ob = (uint64_t)oid << 2;
    uint32_t pr = ord_slab[ob], nx = ord_slab[ob + 1];
    if (pr == 0) lvl_slab[lb + 2] = nx;
    else ord_slab[((uint64_t)pr << 2) + 1] = nx;
    if (nx == 0) lvl_slab[lb + 3] = pr;
    else ord_slab[(uint64_t)nx << 2] = pr;
    ord_slab[ob] = 0; ord_slab[ob + 1] = 0; ord_slab[ob + 2] = 0; ord_slab[ob + 3] = 0;
    if (lvl_slab[lb + 2] == 0) {
        clr_ask_bit(lvl);
        if (lvl == mask_slab[131]) recalc_best_ask();
    }
}

static inline void rec_fill(uint32_t boid, uint32_t soid, uint32_t epx, uint32_t flots) {
    uint64_t fcnt = mask_slab[133] + 1ULL;
    mask_slab[133] = fcnt;
    mask_slab[134] += (uint64_t)flots;
    mask_slab[135] += (uint64_t)epx * (uint64_t)flots;
    mask_slab[138] = (uint64_t)epx;
    uint64_t lo = mask_slab[136];
    uint64_t hi = mask_slab[137];
    uint64_t k = lo ^ (((uint64_t)boid << 32) ^ (uint64_t)soid);
    k = (k ^ (k >> 30)) * 0x9e3779b97f4a7c15ULL;
    k = k ^ (((uint64_t)epx << 32) ^ (uint64_t)flots);
    lo = (k ^ (k >> 27)) * 0xbf58476d1ce4e5b9ULL;
    hi = hi ^ (lo + fcnt * 0x9e3779b97f4a7c15ULL);
    mask_slab[136] = lo;
    mask_slab[137] = hi;
}

static inline void clr_buy_fill(uint64_t btid, uint64_t stid, uint64_t epx, uint64_t flots) {
    int64_t notl = (int64_t)epx * (int64_t)flots;
    uint64_t bb = btid << 3, sb = stid << 3;
    tr_slab[bb]     -= notl;
    tr_slab[bb + 2] += (int64_t)flots;
    tr_slab[bb + 4] += notl;
    tr_slab[bb + 5] += 1;
    tr_slab[bb + 6] += (int64_t)flots;
    tr_slab[sb]     += notl;
    tr_slab[sb + 2] -= (int64_t)flots;
    tr_slab[sb + 3] -= (int64_t)flots;
    tr_slab[sb + 4] -= notl;
    tr_slab[sb + 5] += 1;
    tr_slab[sb + 6] += (int64_t)flots;
}

static inline void clr_sell_fill(uint64_t btid, uint64_t stid, uint64_t epx, uint64_t flots) {
    int64_t notl = (int64_t)epx * (int64_t)flots;
    uint64_t bb = btid << 3, sb = stid << 3;
    tr_slab[bb]     -= notl;
    tr_slab[bb + 1] -= notl;
    tr_slab[bb + 2] += (int64_t)flots;
    tr_slab[bb + 4] += notl;
    tr_slab[bb + 5] += 1;
    tr_slab[bb + 6] += (int64_t)flots;
    tr_slab[sb]     += notl;
    tr_slab[sb + 2] -= (int64_t)flots;
    tr_slab[sb + 4] -= notl;
    tr_slab[sb + 5] += 1;
    tr_slab[sb + 6] += (int64_t)flots;
}

static void eng_reset(uint64_t max_oid) {
    memset(sha_h, 0, sizeof(sha_h));
    memset(lvl_slab, 0, sizeof(lvl_slab));
    memset(mask_slab, 0, sizeof(mask_slab));
    mask_slab[130] = EMPTYLVL;
    mask_slab[131] = EMPTYLVL;
    mask_slab[136] = 0xcbf29ce484222325ULL;
    mask_slab[137] = 0x84222325cbf29ce4ULL;
    mask_slab[138] = 12000ULL;
    uint64_t nclr = max_oid > MAXORD ? MAXORD : max_oid;
    for (uint64_t i = 0; i < nclr; i++) ord_slab[(i << 2) + 3] = 0;
    for (uint64_t t = 0; t < NTR; t++) {
        uint64_t tb = t << 3;
        tr_slab[tb] = INITCASH;
        for (int k = 1; k < 8; k++) tr_slab[tb + k] = 0;
    }
}

static int eng_buy(uint64_t tid, uint32_t oid, uint64_t px, uint64_t lots) {
    if (px < PMIN || px > PMAX || lots == 0 || lots > MAXLOTS || tid >= NTR || oid == 0 || oid >= MAXORD) {
        mask_slab[140]++; return 1;
    }
    uint64_t ob = (uint64_t)oid << 2;
    if (ord_slab[ob + 3] >> 31) { mask_slab[140]++; return 1; }
    uint64_t tb = tid << 3;
    int64_t need = (int64_t)px * (int64_t)lots;
    if (tr_slab[tb + 1] + need > tr_slab[tb]) {
        mask_slab[140]++; tr_slab[tb + 7]++; return 2;
    }
    uint64_t lvl = px - PMIN;
    uint64_t rlots = lots;
    while (rlots > 0) {
        uint64_t ba = mask_slab[131];
        if (ba >= EMPTYLVL || ba > lvl) break;
        uint32_t moid = lvl_slab[(ba << 2) + 2];
        uint64_t mob = (uint64_t)moid << 2;
        uint64_t mlots = ord_slab[mob + 2];
        uint64_t mtid = (ord_slab[mob + 3] >> 16) & 0x3fffULL;
        uint64_t flots = rlots < mlots ? rlots : mlots;
        uint64_t epx = ba + PMIN;
        clr_buy_fill(tid, mtid, epx, flots);
        rec_fill(oid, moid, (uint32_t)epx, (uint32_t)flots);
        if (flots == mlots) pop_ask_head(ba);
        else ord_slab[mob + 2] = (uint32_t)(mlots - flots);
        rlots -= flots;
    }
    if (rlots > 0) {
        tr_slab[tb + 1] += (int64_t)px * (int64_t)rlots;
        ord_slab[ob + 2] = (uint32_t)rlots;
        ord_slab[ob + 3] = 0x80000000u | ((uint32_t)tid << 16) | (uint32_t)lvl;
        push_bid(lvl, oid);
    }
    mask_slab[139]++;
    return 0;
}

static int eng_sell(uint64_t tid, uint32_t oid, uint64_t px, uint64_t lots) {
    if (px < PMIN || px > PMAX || lots == 0 || lots > MAXLOTS || tid >= NTR || oid == 0 || oid >= MAXORD) {
        mask_slab[140]++; return 1;
    }
    uint64_t ob = (uint64_t)oid << 2;
    if (ord_slab[ob + 3] >> 31) { mask_slab[140]++; return 1; }
    uint64_t tb = tid << 3;
    int64_t wpos = tr_slab[tb + 2] - tr_slab[tb + 3] - (int64_t)lots;
    if (wpos < -MAXSHORT) { mask_slab[140]++; tr_slab[tb + 7]++; return 2; }
    if (wpos < 0) {
        int64_t sneed = ((-wpos) * (int64_t)px) / 2;
        if (tr_slab[tb] - tr_slab[tb + 1] < sneed) {
            mask_slab[140]++; tr_slab[tb + 7]++; return 2;
        }
    }
    uint64_t lvl = px - PMIN;
    uint64_t rlots = lots;
    while (rlots > 0) {
        uint64_t bb = mask_slab[130];
        if (bb >= EMPTYLVL || bb < lvl) break;
        uint32_t moid = lvl_slab[bb << 2];
        uint64_t mob = (uint64_t)moid << 2;
        uint64_t mlots = ord_slab[mob + 2];
        uint64_t mtid = (ord_slab[mob + 3] >> 16) & 0x3fffULL;
        uint64_t flots = rlots < mlots ? rlots : mlots;
        uint64_t epx = bb + PMIN;
        clr_sell_fill(mtid, tid, epx, flots);
        rec_fill(moid, oid, (uint32_t)epx, (uint32_t)flots);
        if (flots == mlots) pop_bid_head(bb);
        else ord_slab[mob + 2] = (uint32_t)(mlots - flots);
        rlots -= flots;
    }
    if (rlots > 0) {
        tr_slab[tb + 3] += (int64_t)rlots;
        ord_slab[ob + 2] = (uint32_t)rlots;
        ord_slab[ob + 3] = 0xc0000000u | ((uint32_t)tid << 16) | (uint32_t)lvl;
        push_ask(lvl, oid);
    }
    mask_slab[139]++;
    return 0;
}

static int eng_cancel(uint64_t tid, uint32_t oid) {
    if (oid == 0 || oid >= MAXORD) { mask_slab[142]++; return 3; }
    uint64_t ob = (uint64_t)oid << 2;
    uint32_t meta = ord_slab[ob + 3];
    if ((meta >> 31) == 0) { mask_slab[142]++; return 3; }
    uint64_t owner = (meta >> 16) & 0x3fffULL;
    if (owner != tid) { mask_slab[142]++; return 3; }
    uint64_t rlots = ord_slab[ob + 2];
    uint64_t lvl = meta & 0xfffULL;
    uint32_t side = (meta >> 30) & 1u;
    uint64_t tb = tid << 3;
    if (side == 0) {
        unlink_bid(lvl, oid);
        tr_slab[tb + 1] -= (int64_t)(lvl + PMIN) * (int64_t)rlots;
    } else {
        unlink_ask(lvl, oid);
        tr_slab[tb + 3] -= (int64_t)rlots;
    }
    mask_slab[141]++;
    return 0;
}

static inline int eng_event(uint32_t op, uint32_t side, uint32_t tid, uint32_t oid,
                            uint32_t px, uint32_t lots, int proof_mode) {
    uint64_t seq = ++mask_slab[132];
    if (proof_mode == 1) {
        uint32_t emeta = (op << 24) | (side << 16) | tid;
        msha_step_openssl((uint32_t)seq, emeta, oid, px, lots);
    } else if (proof_mode == 2) {
        uint32_t emeta = (op << 24) | (side << 16) | tid;
        msha_step_sw((uint32_t)seq, emeta, oid, px, lots);
    }
    if (op == 1) return side == 0 ? eng_buy(tid, oid, px, lots) : eng_sell(tid, oid, px, lots);
    if (op == 2) return eng_cancel(tid, oid);
    mask_slab[140]++;
    return 1;
}

static void hash_u64_pair(uint32_t tag, uint64_t a, uint64_t b) {
    msha_step_sw(tag, (uint32_t)(a >> 32), (uint32_t)a, (uint32_t)(b >> 32), (uint32_t)b);
}

static void eng_settle_hash(void) {
    for (uint64_t t = 0; t < NTR; t++) {
        uint64_t tb = t << 3;
        hash_u64_pair((uint32_t)(0x1000 + t), (uint64_t)tr_slab[tb], (uint64_t)tr_slab[tb + 1]);
        hash_u64_pair((uint32_t)(0x2000 + t), (uint64_t)tr_slab[tb + 2], (uint64_t)tr_slab[tb + 3]);
        hash_u64_pair((uint32_t)(0x3000 + t), (uint64_t)tr_slab[tb + 4], (uint64_t)tr_slab[tb + 6]);
    }
    hash_u64_pair(0x4000, mask_slab[133], mask_slab[134]);
    hash_u64_pair(0x4001, mask_slab[135], mask_slab[136]);
    hash_u64_pair(0x4002, mask_slab[137], mask_slab[130]);
    hash_u64_pair(0x4003, mask_slab[131], mask_slab[139]);
    hash_u64_pair(0x4004, mask_slab[140], mask_slab[141]);
}

static int eng_check_conserve(void) {
    int64_t scash = 0, spos = 0, sdm = 0;
    for (uint64_t t = 0; t < NTR; t++) {
        uint64_t tb = t << 3;
        int64_t c = tr_slab[tb], rc = tr_slab[tb + 1], p = tr_slab[tb + 2];
        int64_t rs = tr_slab[tb + 3], dm = tr_slab[tb + 4];
        if (rc < 0) return 1;
        if (rc > c) return 2;
        if (rs < 0) return 3;
        if (c + dm != INITCASH) return 4;
        scash += c; spos += p; sdm += dm;
    }
    if (scash != (int64_t)NTR * INITCASH) return 5;
    if (spos != 0) return 6;
    if (sdm != 0) return 7;
    if (mask_slab[130] < EMPTYLVL && mask_slab[131] < EMPTYLVL && mask_slab[130] >= mask_slab[131]) return 8;
    return 0;
}

static inline uint64_t rng_next(void) {
    uint64_t z = rng_st + 0x9e3779b97f4a7c15ULL;
    rng_st = z;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void wk_gen(uint64_t n, uint64_t seed) {
    rng_st = seed;
    uint64_t mid = 12000ULL, nxid = 1ULL;
    for (uint64_t i = 0; i < n; i++) {
        uint64_t r1 = rng_next();
        uint64_t r2 = rng_next();
        if ((i & 7ULL) == 0) {
            uint64_t st = r1 % 5ULL;
            if (st < 2ULL) mid -= (2ULL - st);
            else mid += (st - 2ULL);
            if (mid < 10500ULL) mid = 10500ULL;
            if (mid > 13500ULL) mid = 13500ULL;
        }
        uint64_t wb = i << 2;
        int docxl = (nxid > 32ULL && ((r1 >> 8) % 100ULL) < 35ULL);
        if (docxl) {
            uint64_t win = nxid - 1ULL;
            if (win > 512ULL) win = 512ULL;
            uint64_t toid = (nxid - 1ULL) - (r2 % win);
            uint32_t tid = oid_tid[toid];
            wk_ord[wb] = 0x02000000u | tid;
            wk_ord[wb + 1] = (uint32_t)toid;
            wk_ord[wb + 2] = 0;
            wk_ord[wb + 3] = 0;
        } else {
            uint64_t oid = nxid++;
            uint64_t tid = r2 & 63ULL;
            oid_tid[oid] = (uint8_t)tid;
            uint64_t side = (r2 >> 6) & 1ULL;
            uint64_t lots = 1ULL + ((r2 >> 7) % 50ULL);
            uint64_t bkt = (r2 >> 16) % 100ULL;
            uint64_t px;
            if (bkt < 70ULL) {
                uint64_t off = 1ULL + ((r2 >> 24) % 15ULL);
                px = (side == 0) ? (mid - off) : (mid + off);
            } else {
                uint64_t off = (r2 >> 24) % 6ULL;
                px = (side == 0) ? ((mid + off) - 2ULL) : ((mid + 2ULL) - off);
            }
            if (px < PMIN) px = PMIN;
            if (px > PMAX) px = PMAX;
            wk_ord[wb] = 0x01000000u | ((uint32_t)side << 16) | (uint32_t)tid;
            wk_ord[wb + 1] = (uint32_t)oid;
            wk_ord[wb + 2] = (uint32_t)px;
            wk_ord[wb + 3] = (uint32_t)lots;
        }
    }
}

static void wk_exec(uint64_t n, int proof_mode) {
    for (uint64_t i = 0; i < n; i++) {
        uint64_t wb = i << 2;
        uint32_t w0 = wk_ord[wb];
        eng_event(w0 >> 24, (w0 >> 16) & 1u, w0 & 0xffffu,
                  wk_ord[wb + 1], wk_ord[wb + 2], wk_ord[wb + 3], proof_mode);
    }
}

static void wk_run(uint64_t n, int proof_mode) {
    eng_reset(n + 16);
    wk_exec(n, proof_mode);
}

static void lat_reset(void) {
    memset(lat_hist, 0, sizeof(lat_hist));
    lat_cnt = lat_max = lat_sum = lat_ovf = 0;
}

static inline void lat_add(uint64_t ns) {
    lat_cnt++; lat_sum += ns;
    if (ns > lat_max) lat_max = ns;
    if (ns >= HISTMAX) { lat_ovf++; lat_hist[HISTMAX - 1]++; }
    else lat_hist[ns]++;
}

static uint64_t lat_pct(uint64_t num, uint64_t den) {
    if (lat_cnt == 0) return 0;
    uint64_t tgt = (lat_cnt * num) / den;
    if (tgt == 0) tgt = 1;
    uint64_t acc = 0;
    for (uint64_t i = 0; i < HISTMAX; i++) {
        acc += lat_hist[i];
        if (acc >= tgt) return i;
    }
    return lat_max;
}

static void print_sha(void) {
    for (int i = 0; i < 8; i++) printf("%08x", sha_h[i]);
}

static void bench_mode(uint64_t n, int proof_mode, const char *label, int trials) {
    wk_run(n, proof_mode);
    uint64_t best_ns = ~0ULL;
    for (int tr = 0; tr < trials; tr++) {
        eng_reset(n + 16);
        uint64_t t0 = monons_c();
        wk_exec(n, proof_mode);
        uint64_t t1 = monons_c();
        uint64_t dt = t1 - t0;
        if (dt < best_ns) best_ns = dt;
        printf("TRIAL=%d %llu\n", tr, (unsigned long long)dt);
    }
    printf("MODE=%s orders=%llu total_ns=%llu mean_ns=%llu ops_sec=%llu\n",
           label, (unsigned long long)n, (unsigned long long)best_ns,
           (unsigned long long)(best_ns / n),
           (unsigned long long)((n * 1000000000ULL) / best_ns));
    printf("fills=%llu vol=%llu notional=%llu acc=%llu rej=%llu cxl_ok=%llu cxl_miss=%llu best_bid=%llu best_ask=%llu\n",
           (unsigned long long)mask_slab[133], (unsigned long long)mask_slab[134],
           (unsigned long long)mask_slab[135], (unsigned long long)mask_slab[139],
           (unsigned long long)mask_slab[140], (unsigned long long)mask_slab[141],
           (unsigned long long)mask_slab[142], (unsigned long long)mask_slab[130],
           (unsigned long long)mask_slab[131]);
    printf("trade_digest=%016llx%016llx conserve_rc=%d\n",
           (unsigned long long)mask_slab[137], (unsigned long long)mask_slab[136],
           eng_check_conserve());
    printf("order_chain_sha256="); print_sha(); printf("\n");
    eng_settle_hash();
    printf("settle_root_sha256="); print_sha(); printf("\n");

    // Batch-64 latency
    eng_reset(n + 16);
    lat_reset();
    for (uint64_t b = 0; b < n / 64; b++) {
        uint64_t base = b * 64;
        uint64_t t0 = monons_c();
        for (uint64_t j = 0; j < 64; j++) {
            uint64_t wb = (base + j) << 2;
            uint32_t w0 = wk_ord[wb];
            eng_event(w0 >> 24, (w0 >> 16) & 1u, w0 & 0xffffu,
                      wk_ord[wb + 1], wk_ord[wb + 2], wk_ord[wb + 3], proof_mode);
        }
        uint64_t t1 = monons_c();
        lat_add((t1 - t0) / 64);
    }
    printf("b64_p50_ns=%llu b64_p99_ns=%llu b64_p999_ns=%llu b64_max_ns=%llu\n",
           (unsigned long long)lat_pct(500, 1000), (unsigned long long)lat_pct(990, 1000),
           (unsigned long long)lat_pct(999, 1000), (unsigned long long)lat_max);

    // Raw per-order latency
    eng_reset(n + 16);
    lat_reset();
    for (uint64_t i = 0; i < n; i++) {
        uint64_t wb = i << 2;
        uint32_t w0 = wk_ord[wb];
        uint64_t t0 = monons_c();
        eng_event(w0 >> 24, (w0 >> 16) & 1u, w0 & 0xffffu,
                  wk_ord[wb + 1], wk_ord[wb + 2], wk_ord[wb + 3], proof_mode);
        uint64_t t1 = monons_c();
        lat_add(t1 - t0);
    }
    printf("raw1_p50_ns=%llu raw1_p99_ns=%llu raw1_p999_ns=%llu raw1_max_ns=%llu\n",
           (unsigned long long)lat_pct(500, 1000), (unsigned long long)lat_pct(990, 1000),
           (unsigned long long)lat_pct(999, 1000), (unsigned long long)lat_max);
}

int main(void) {
    const uint64_t n = 100000ULL;
    const uint64_t seed = 0x4f4d454741323032ULL;
    printf("OMEGA_MATCH_V1 engine=c_gcc_o3\n");
    wk_gen(n, seed);

    uint64_t t0 = monons_c();
    volatile uint64_t acc = 0;
    for (int i = 0; i < 10000; i++) acc += monons_c() & 1ULL;
    uint64_t t1 = monons_c();
    printf("CLOCK_FLOOR_NS=%llu\n", (unsigned long long)((t1 - t0) / 10000ULL));

    bench_mode(n, 0, "FAST_PURE_MATCH", 7);
    bench_mode(n, 1, "PROOF_SHA256_OPENSSL", 7);
    bench_mode(n, 2, "PROOF_SHA256_SW", 7);
    return 0;
}
