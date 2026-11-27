# `omega-match` — Sovereign Pure-Omega Limit Order Book & Clearing Engine

**Market #1: Financial Exchanges, Order Matching & Clearing** — a pure seeded OM-2, sub-microsecond, zero-allocation, integer-tick Limit Order Book & Clearing Engine with wire-speed FIPS 180-4 SHA-256 anti-front-running proof chains, Exact Algebraic Delta Margin (`M_new = M_old + dPos * Price`), 3-of-4 BFT deterministic replay, and a machine-checked Lean 4 formal proof (**0 `sorry`, 0 extra axioms**).

> **Why neither Wall Street C++/Java exchanges nor crypto DEXs can play this game:**
> - **Wall Street C++/Java engines** deliver nanosecond matching but are opaque black boxes with dynamic dependency chains, C/C++ memory/overflow UB, and zero per-order cryptographic proof against sequencer front-running.
> - **Crypto DEXs / rollups** offer auditability but run at milliseconds-to-seconds with floating-point/gas overhead and MEV extraction.
> - **`omega-match`** compiles from a **408-byte seed** into a **45.2 KiB zero-dependency static AArch64 ELF** with **mandatory runtime bounds checks, hardware signed-overflow traps, executable `requires` contracts, 16 Lean-4-proved theorems**, **37.0M orders/sec (`27 ns`) pure matching**, and **5.09M orders/sec (`196 ns`, `p99 = 221 ns`) WITH full per-order FIPS 180-4 SHA-256 anti-front-running proofs** — **1.52× faster than `gcc -O3 -mcpu=native` + OpenSSL `SHA256()`** and **100% bit-exact deterministic across DGX Spark Grace AArch64 and Apple M2**.

---

## Measured Hardware Results (`MEASURED_DGX_SPARK_GRACE_A64`, `taskset -c 5`)

Benchmark: **100,000 deterministic realistic orders** (64 traders, 4,096 tick levels `[10000..14095]`, 65% passive/aggressive limit inserts + 35% cancels → `42,198` fills, `549,408` lots, `6,618,359,438` ticks notional) pinned strictly to **DGX Spark Cortex-X925 CPU 5 (`3.9 GHz`)**.

| Engine & Mode | Median Throughput | Mean Latency | `b64 p50` | `b64 p99` | `b64 p99.9` | `b64 max` | Binary Size | Parity |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| **OM-2 `omega-match` (Pure Matching)** | **37,038,065 ops/s** | **27.0 ns** | **29 ns** | **36 ns** | **66 ns** | **74 ns** | **45.2 KiB static** | **EXACT** |
| C `gcc -O3 -mcpu=native` (Pure, unsafe) | 88,695,807 ops/s | 11.3 ns | 12 ns | 14 ns | 16 ns | 82 ns | 69.8 KiB + `glibc` | EXACT |
| Python 3.12 (Pure) | 1,235,845 ops/s | 809.2 ns | 789 ns | 1,243 ns | 1,334 ns | 1,390 ns | Script + CPython | EXACT |
| **OM-2 `omega-match` (Per-Order SHA-256 Proof)** | **5,094,602 ops/s** | **196.3 ns** | **197 ns** | **221 ns** | **237 ns** | **467 ns** | **45.2 KiB static** | **EXACT** |
| C `gcc -O3 -mcpu=native` + OpenSSL `SHA256()` | 3,348,020 ops/s | 298.7 ns | 299 ns | 326 ns | 337 ns | 358 ns | 69.8 KiB + `libcrypto` | EXACT |
| C `gcc -O3 -mcpu=native` + Unrolled Scalar SHA-256 | 8,430,715 ops/s | 118.6 ns | 119 ns | 123 ns | 153 ns | 165 ns | 69.8 KiB + `glibc` | EXACT |
| Python 3.12 + `hashlib.sha256` | 732,043 ops/s | 1,366.0 ns | 1,346 ns | 1,828 ns | 1,923 ns | 2,005 ns | Script + OpenSSL | EXACT |

### Bit-Exact Parity & Cross-Architecture Determinism

All **5** independent runs — **DGX Spark OM-2**, **Apple M2 `target a64macos` OM-2** (`2.43M ops/s`), **C OpenSSL**, **C scalar SHA-256**, and **Python 3 `hashlib`** — produce identical 64-hex cryptographic digests:
- `trade_digest` (128-bit): `a12b9d1993aa59a11fe01581ad5fa3fc`
- `order_chain_sha256`: `913ce7ba4080fca72c28892a064884f9519487c87ed525e5087e01d28993ba79`
- `settle_root_sha256`: `4a6a91bd9eae7daffe0f6ec47a962428ee2efd401c0f6932643ec4b03d29aa19`
- Spark 2x compile determinism: `6a163fcface5877e1e9e62afa2967c663dec901f5e9d0d70b95e9ad28cf7ddb8` (Build 1 == Build 2)
- Apple M2 2x compile determinism: `d9f9c033e14676a50c05ac375c35dfeae1ac8a1e97ff9bbe80059ce618abe4ef` (Build 1 == Build 2)

---

## Architecture Highlights

1. **Zero-Allocation Fixed-Slab Integer-Tick LOB (`om/core.om`):**
   - 262,144-slot intrusive doubly-linked FIFO slab (`4 × uint32 = 16 bytes/order`, 4 orders per cache line), 4,096 integer price levels, and a **2-level 64-bit occupancy bitmask** (`msb64`/`lsb64`) giving **strict zero-loop O(1)** best-bid / best-ask recovery across arbitrary tick gaps.
   - Hot globals declared first so OM-2 pins `ord_slab`, `lvl_slab`, `tr_slab`, `mask_slab`, `sha_k`, `sha_st`, and `obuf` directly into AArch64 hardware registers `X18..X26`.
   - Zero floats, zero heap allocation, hardware Trap 1 on signed `long` balance overflow.
2. **Wire-Speed Anti-Front-Running Proof Chain (`msha_step`):**
   - Chains every incoming order/cancel on arrival via canonical 52-byte single-block FIPS 180-4 SHA-256 (`H_n = SHA256(H_{n-1} || seq || meta || oid || px || lots)`), using OM-2 `rotr` + 48/64-unrolled schedule and rounds directly on pinned words — cross-verified byte-for-byte against `omega-mv/seed/ng/sha256.om`, OpenSSL, and Python `hashlib`.
3. **Exact Algebraic Delta Margin (`O(1)` per fill):**
   - Every fill updates `cash`, `pos`, and cumulative signed notional `deltaM` (`M_new = M_old + dPos * Price`). Trader equity and PnL at any mark price `P_mark` evaluate in O(1) (`Equity = cash + pos * P_mark = INITCASH + pos * P_mark - deltaM`) with zero book rescans.
4. **3-of-4 BFT Deterministic Replay:**
   - Runs 4 independent replicas and enforces a 3-of-4 Byzantine quorum over `(order_chain_sha256, settle_root_sha256)`: clean `4/4` commits, 1 front-running Byzantine replica quarantines with `3/4` quorum, 2 Byzantine replicas trigger `QUORUM_HALT` (`2 < 3`).
5. **Machine-Checked Lean 4 Formal Proof (`proof/MatchConservation.lean`):**
   - **16/16 theorems proved** under Lean `v4.36.0` (**0 `sorry`, 0 extra axioms**, zero Mathlib dependency):
     - Exact Cash, Inventory, Delta-Margin, Book-Identity, and Total-Equity Conservation (`trade_conserves_*`)
     - Inductive Non-Negative Cash & Reservation Solvency (`*_preserves_nonneg`)
     - Strict Price-Time Priority & Non-Crossing Spread Preservation (`insert_bid_preserves_priority`, `rest_*_preserves_noncrossing`, `heads_noncrossing_implies_all`)
     - 3 formal negative controls proving broken models violate each invariant.

---

## Repository Layout

- [`om/core.om`](om/core.om) — Reusable pure OM-2 matching, clearing, SHA-256, and BFT core library
- [`om/omega_match.om`](om/omega_match.om) — Standalone pure OM-2 matching & benchmark CLI (`omc < om/omega_match.om > omega_match`)
- [`om/gate.om`](om/gate.om) — 12-check verification & negative/refusal gate (concatenated with `seed/ng/sha256.om`)
- [`proof/MatchConservation.lean`](proof/MatchConservation.lean) — Self-contained Lean 4 formal proof (16 theorems, 0 `sorry`, 0 extra axioms)
- [`bench/omega_match_c.c`](bench/omega_match_c.c) — C11 reference (`gcc -O3 -mcpu=native -lcrypto`) with OpenSSL + unrolled scalar SHA-256
- [`bench/omega_match_py.py`](bench/omega_match_py.py) — Python 3 reference (`hashlib.sha256`)
- [`scripts/build_and_verify.sh`](scripts/build_and_verify.sh) — One-command build, 2x determinism, gate, Lean 4, and SHA256SUMS verifier
- [`docs/evidence/RECEIPT.md`](docs/evidence/RECEIPT.md) — Full hardware receipt, raw numbers, and honest caveats
- [`docs/evidence/results.json`](docs/evidence/results.json) — Machine-readable benchmark, parity, and proof telemetry
- [`docs/evidence/SHA256SUMS.txt`](docs/evidence/SHA256SUMS.txt) — Content-addressed checksums of all source and evidence files

---

## Quick Verification

```sh
# 1. Verify all 16 Lean 4 theorems (pure Lean 4, no Mathlib needed)
lean proof/MatchConservation.lean

# 2. Build & run OM-2 engine + 12-check gate (on Linux AArch64 with pinned seed/out/omc)
OMC=/path/to/omega-mv/seed/out/omc SHA256_OM=/path/to/omega-mv/seed/ng/sha256.om \
  sh scripts/build_and_verify.sh

# 3. Run head-to-head benchmarks on pinned CPU 5
taskset -c 5 ./bin/omega_match_1
taskset -c 5 ./bin/omega_match_c
taskset -c 5 python3 bench/omega_match_py.py
```

## Honest Caveats

- Unsafe `gcc -O3 -mcpu=native` remains **2.39× faster** on raw matching (no runtime bounds checks, no signed-overflow traps, hardware `CLZ`/`RBIT`) and **1.65× faster** with hand-unrolled scalar SHA-256 (and ARMv8 SIMD `vsha256hq_u32` intrinsics would widen that further), whereas OM-2 beats C + OpenSSL `SHA256()` by **1.52×** and Python 3 by **6.96×–29.97×** while preserving full memory/overflow/contract safety and a 45.2 KiB seed-built static binary.
- OM-2 `monons` uses a `114 ns` kernel `svc` syscall (vs C vDSO `22 ns`), so both batch-64 amortized and raw single-order latencies are reported transparently in [`docs/evidence/RECEIPT.md`](docs/evidence/RECEIPT.md).
- Lean 4 proves invariants over the explicit transition model (`proof/MatchConservation.lean`), not `omc`'s machine-code generator; current scope is single-instrument in-memory matching/clearing without TCP/FIX networking or disk WAL.
