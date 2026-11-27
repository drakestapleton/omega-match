# `omega-match` Hardware Verification & Benchmark Receipt

- **Evidence Class:** `MEASURED_DGX_SPARK_GRACE_A64` (single-core hardware measurement pinned with `taskset -c 5` on Cortex-X925, 3900 MHz max) + `EXERCISED` cross-architecture determinism on Apple Silicon M2 (`target a64macos`) + `PROVED` Lean 4 formal invariants.
- **Claim Ladder Status:** `VERIFIED` (host/CPU hardware benchmarked, negative/refusal gate passed 12/12, Lean 4 kernel-verified 16/16 with 0 `sorry` and 0 extra axioms; not a production exchange deployment or regulated venue qualification).

## 1. Pinned Toolchain & Hardware

| Component | Identity |
|---|---|
| Host CPU (Primary Benchmark) | NVIDIA DGX Spark (Grace ARMv9), pinned strictly to **CPU 5 (Cortex-X925, 3900 MHz)** via `taskset -c 5` |
| Cross-Architecture Host | Apple Silicon M2 (macOS ARM64 Mach-O) |
| Seeded OM-2 Compiler (Spark) | `omega-mv/seed/out/omc`, SHA-256 `28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072` (rebuilt from 408-byte `seed0.hex`) |
| FIPS 180-4 Reference Unit | `omega-mv/seed/ng/sha256.om`, SHA-256 `d1493267d0c2e5f574c0a5634e81e122b17322ac05f67b3b3a8034bc39097c5e` |
| Seeded OM-2 Compiler (macOS) | `omc-macos` (`target a64macos`), SHA-256 `68a590c37dfb1ec37a183f0032e02db1570db299266f574f65556edfc70feb9c` |
| C Reference Compiler | `gcc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0` (`-O3 -mcpu=native -Wall -Wextra -lcrypto`) |
| Python Reference Runtime | `Python 3.12.3` (`hashlib.sha256`) |
| Lean 4 Proof Verifier | `Lean 4.36.0` (`aarch64-unknown-linux-gnu`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) |

## 2. Deterministic Build & Binary Footprints

| Artifact | Target | Size (bytes) | Size (KiB) | SHA-256 (2x compile check) |
|---|---|---:|---:|---|
| `om/omega_match.om` → `omega_match` | Linux AArch64 static ELF (zero deps) | `46,280` | `45.2` | `6a163fcface5877e1e9e62afa2967c663dec901f5e9d0d70b95e9ad28cf7ddb8` (Build 1 == Build 2) |
| `seed/ng/sha256.om` + `om/gate.om` → `gate` | Linux AArch64 static ELF (zero deps) | `53,164` | `51.9` | `d3f443908c68595a81eab07a644f67f3fc7ffb9fb0f548602ca94728c2d7124d` |
| `target a64macos` + `om/omega_match.om` | macOS ARM64 Mach-O (zero deps) | `82,720` | `80.8` | `d9f9c033e14676a50c05ac375c35dfeae1ac8a1e97ff9bbe80059ce618abe4ef` (Build 1 == Build 2) |
| `bench/omega_match_c.c` → `omega_match_c` | Linux AArch64 dynamic ELF (`glibc` + `libcrypto.so.3`) | `71,512` | `69.8` | `003f180f9276247ee8f4cc93c48420a365b9e89d18b9be11c87fe4a1aa1df430` |

## 3. Head-to-Head Benchmark (`MEASURED_DGX_SPARK_GRACE_A64`, `taskset -c 5`)

Workload: **100,000 deterministic realistic orders** (SplitMix64 seed `0x4f4d454741323032`, 64 traders, 4,096 integer tick levels `[10000..14095]`, 65% passive/aggressive limit inserts + 35% cancels, resulting in **42,198 fills**, **549,408 lots**, **6,618,359,438 ticks notional**, **16,497 live cancels**). Setup/reset is excluded from timing across all engines.

### 3a. Throughput & Mean Latency (7 timed trials after 1 warmup for OM-2 & C; 3 trials for Python)

| Engine & Mode | Median (orders/sec) | Best (orders/sec) | Median Mean (ns/ord) | Best Mean (ns/ord) | Binary / Deps |
|---|---:|---:|---:|---:|---|
| **OM-2 `omega-match` — Pure Matching (`FAST_PURE_MATCH`)** | **37,038,065** | **37,208,513** | **27.00** | **26.88** | **45.2 KiB static ELF (0 deps)** |
| C `gcc -O3 -mcpu=native` — Pure Matching (unsafe, no checks) | 88,695,807 | 89,350,094 | 11.27 | 11.19 | 69.8 KiB + `glibc` |
| Python 3.12 — Pure Matching | 1,235,845 | 1,259,883 | 809.16 | 793.72 | Script + ~30 MiB CPython |
| **OM-2 `omega-match` — Wire-Speed FIPS 180-4 SHA-256 (`PROOF_SHA256_CHAIN`)** | **5,094,602** | **5,105,706** | **196.29** | **195.86** | **45.2 KiB static ELF (0 deps)** |
| C `gcc -O3 -mcpu=native` + OpenSSL `SHA256()` (`PROOF_SHA256_OPENSSL`) | 3,348,020 | 3,351,086 | 298.68 | 298.41 | 69.8 KiB + `glibc` + `libcrypto.so.3` |
| C `gcc -O3 -mcpu=native` + Unrolled Scalar SHA-256 (`PROOF_SHA256_SW`) | 8,430,715 | 8,436,600 | 118.61 | 118.53 | 69.8 KiB + `glibc` |
| Python 3.12 + `hashlib.sha256` (`PROOF_SHA256_HASHLIB`) | 732,043 | 734,349 | 1,366.04 | 1,361.75 | Script + CPython + OpenSSL |

### 3b. Latency Percentiles (Batch-64 Amortized & Raw Single-Order, ns)

Clock floor measured independently on CPU 5: OM-2 `monons` syscall = **114 ns** (`svc #0`, no vDSO); C `clock_gettime(CLOCK_MONOTONIC)` = **22 ns** (vDSO `cntvct_el0`); Python `time.monotonic_ns()` = **74 ns**. Batch-64 amortization reduces timer overhead below `1.8 ns/order` for OM-2 and `0.35 ns/order` for C.

| Engine & Mode | `b64 p50` | `b64 p99` | `b64 p99.9` | `b64 max` | `raw1 p50` (incl. clock) | `raw1 p99` | `raw1 p99.9` | `raw1 max` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **OM-2 `FAST_PURE_MATCH`** | **29 ns** | **36 ns** | **66 ns** | **74 ns** | 144 ns | 240 ns | 304 ns | 6,032 ns |
| C `FAST_PURE_MATCH` | 12 ns | 14 ns | 16 ns | 82 ns | 32 ns | 48 ns | 64 ns | 26,512 ns |
| Python `FAST_PURE_MATCH` | 789 ns | 1,243 ns | 1,334 ns | 1,390 ns | 464 ns | 4,416 ns | 5,904 ns | 66,257 ns |
| **OM-2 `PROOF_SHA256_CHAIN`** | **197 ns** | **221 ns** | **237 ns** | **467 ns** | 304 ns | 384 ns | 464 ns | 3,024 ns |
| C `PROOF_SHA256_OPENSSL` | 299 ns | 326 ns | 337 ns | 358 ns | 320 ns | 352 ns | 384 ns | 13,488 ns |
| C `PROOF_SHA256_SW` | 119 ns | 123 ns | 153 ns | 165 ns | 144 ns | 160 ns | 192 ns | 2,432 ns |
| Python `PROOF_SHA256_HASHLIB` | 1,346 ns | 1,828 ns | 1,923 ns | 2,005 ns | 976 ns | 5,072 ns | 6,688 ns | 12,368 ns |

### 3c. Key Measured Ratios (Median Throughput)

- **OM-2 Proof vs C + OpenSSL `SHA256()`:** **1.52× faster** (`5.09M` vs `3.35M ops/sec`) — zero-dependency unrolled OM-2 SHA-256 directly over pinned `X25` words outperforms OpenSSL's one-shot `SHA256()` dynamic dispatch + context setup on 52-byte messages.
- **OM-2 Proof vs Python 3 + `hashlib`:** **6.96× faster** (`5.09M` vs `0.73M ops/sec`).
- **OM-2 Pure Match vs Python 3:** **29.97× faster** (`37.04M` vs `1.24M ops/sec`).
- **C Pure Match vs OM-2 Pure Match:** C is **2.39× faster** (`88.70M` vs `37.04M ops/sec`) — honest regression explained in Section 7.
- **C Hand-Unrolled Scalar SHA-256 vs OM-2 Proof:** C is **1.65× faster** (`8.43M` vs `5.09M ops/sec`) — honest regression explained in Section 7.

## 4. Five-Way Bit-Exact Parity (2 Hardware Architectures, 3 Languages, 4 SHA-256 Implementations)

Every single engine (DGX Spark OM-2, Apple M2 `target a64macos` OM-2, C OpenSSL, C scalar SW, Python 3 `hashlib`) produced **100% bit-exact identical** outputs:

| Check Field | Observed Value (Identical Across All 5 Runs) |
|---|---|
| `orders` / `fills` / `vol` / `notional` | `100000` / `42198` / `549408` / `6618359438` |
| `acc` / `rej` / `cxl_ok` / `cxl_miss` | `64846` / `0` / `16497` / `18657` |
| `best_bid` / `best_ask` (tick offsets) | `2075` ($120.75) / `2089` ($120.89) (`best_bid < best_ask`) |
| `conserve_rc` | `0` (all 8 conservation & solvency checks PASS) |
| `trade_digest` (128-bit) | `a12b9d1993aa59a11fe01581ad5fa3fc` |
| `FAST settle_root_sha256` | `d9738c191fbe0ea007ef0cbb2c0471dcc11c03b074f8d3d454850407adb8600e` |
| `PROOF order_chain_sha256` | `913ce7ba4080fca72c28892a064884f9519487c87ed525e5087e01d28993ba79` |
| `PROOF settle_root_sha256` | `4a6a91bd9eae7daffe0f6ec47a962428ee2efd401c0f6932643ec4b03d29aa19` |

Cross-architecture Apple M2 single-run `PROOF_SHA256_CHAIN`: `2,425,151 ops/sec` (`412 ns/order`), `MAC_DIGEST_RC=0`, matching Spark's `order_chain_sha256` and `settle_root_sha256` byte-for-byte.

## 5. Verification Gate (`om/gate.om` + `seed/ng/sha256.om`)

Command: `taskset -c 5 ./gate_bin` → **`GATE_PASS checks=12 pass=12 fail=0`** (`exit 0`).

1. **Check 1 (FIPS 180-4 Reference Parity):** 5 chained 52-byte steps of unrolled OM-2 `msha_step` verified byte-for-byte (32/32 bytes each) against `omega-mv/seed/ng/sha256.om` `sh_all 52`.
2. **Check 2 (Price-Time Priority):** Higher bid price wins over earlier lower bid; earlier arrival wins FIFO at equal tick; resting remainder stays at head.
3. **Check 3 (Exact Algebraic Delta Margin):** `Equity(t, P_mark) == INITCASH + (pos*P_mark - deltaM)` verified across `P_mark ∈ {11500, 12000, 12500}` in O(1).
4. **Check 4 (Margin & Solvency Refusals):** Over-cash BUY (`RC=2`), second BUY exceeding remaining free cash (`RC=2`), under-collateralized short SELL (`RC=2`), and SELL exceeding `MAXSHORT` (`RC=2`) all refused with zero book mutation.
5. **Check 5 (Invalid Input & Unauthorized Cancel Refusals):** Out-of-range prices (`9999`, `14096`), zero/excess qty (`0`, `1000001`), invalid trader (`64`), zero/duplicate OID (`RC=1`), wrong-trader cancel (`RC=3`), and double-cancel (`RC=3`) all refused cleanly; authorized cancel releases `res_cash` to exact `0`.
6. **Check 6 (Front-Running Reorder Tamper Refusal):** Swapping adjacent orders `42 ↔ 43` alters final SHA-256 chain root.
7. **Check 7 (1-Bit Payload Tamper Refusal):** Flipping LSB of order 100 price alters final SHA-256 chain root.
8. **Check 8 (Clean Replay Determinism):** Unmodified replay reproduces exact 8/8 SHA-256 words.
9. **Checks 9–11 (3-of-4 BFT Deterministic Replay):** 4 honest replicas → quorum `4` (`COMMIT`); 1 Byzantine front-running replica → quorum `3` (`COMMIT` + quarantine); 2 distinct Byzantine replicas → max cluster `2 < 3` (`QUORUM_HALT`).
10. **Check 12 (Full 100K Conservation):** `eng_check_conserve == 0`, non-zero fills and cancels across 100,000 orders.

## 6. Formal Lean 4 Proof (`proof/MatchConservation.lean`)

- **Verdict:** `PROVED (axioms: subset of [propext, Classical.choice, Quot.sound]; 0 sorry; 0 extra axioms)`
- **Model-to-System Link:** `Account` mirrors the 8-`long` row of `tr_slab` in `om/core.om`; `execTrade` mirrors `clr_buy_fill` / `clr_sell_fill`; `reserveBuy` / `releaseBuy` mirror `eng_rest_bid` / `eng_cxl_bid`; `OrderedBy bidPrecedes` / `NonCrossing` mirror `lvl_slab` + `mask_slab`. This is a hand-transcribed mathematical model of the core transitions (not a verified compiler proof of `omc` AArch64 machine code).
- **Exact Lean 4.36.0 Output (`LEAN_EXIT=0`):**
  - `OmegaMatch.trade_conserves_cash`: `[propext, Quot.sound]`
  - `OmegaMatch.trade_conserves_pos`: `[propext, Quot.sound]`
  - `OmegaMatch.trade_conserves_deltaM`: `[propext, Quot.sound]`
  - `OmegaMatch.trade_preserves_book_identity`: `[propext, Quot.sound]`
  - `OmegaMatch.trade_conserves_total_equity`: `[propext, Quot.sound]`
  - `OmegaMatch.aggressive_buy_fill_preserves_nonneg`: `[propext, Classical.choice, Quot.sound]`
  - `OmegaMatch.passive_buy_fill_preserves_nonneg`: `[propext, Classical.choice, Quot.sound]`
  - `OmegaMatch.buy_rest_preserves_nonneg`: `[propext, Classical.choice, Quot.sound]`
  - `OmegaMatch.cancel_buy_preserves_nonneg`: `[propext, Classical.choice, Quot.sound]`
  - `OmegaMatch.insert_bid_preserves_priority`: `[propext, Classical.choice, Quot.sound]`
  - `OmegaMatch.rest_bid_preserves_noncrossing`: `[propext]`
  - `OmegaMatch.rest_ask_preserves_noncrossing`: `[propext]`
  - `OmegaMatch.heads_noncrossing_implies_all`: `[propext, Classical.choice, Quot.sound]`
  - `OmegaMatch.neg_control_broken_mint_violates_cash`: **no axioms**
  - `OmegaMatch.neg_control_unreserved_buy_violates_nonneg`: `[propext, Quot.sound]`
  - `OmegaMatch.neg_control_crossing_book_violates_spread`: `[propext, Quot.sound]`

## 7. Honest Caveats, Regressions & Limits

1. **C `gcc -O3 -mcpu=native` beats OM-2 on raw unsafe matching (`2.39×`) and hand-unrolled scalar SHA-256 (`1.65×`):**
   - `omc` is a 408-byte-seed, single-pass non-spilling compiler (16-register pool) that emits mandatory array bounds checks, hardware signed-overflow traps (`long`), and executable `requires` contracts on every path, and lacks GCC's instruction scheduler, hardware `CLZ`/`RBIT` intrinsics (`msb64`/`lsb64` use 6 branches instead of 1 instruction), and ARMv8 `SHA256H`/`SHA256SU0` SIMD crypto instructions.
   - Notably, OM-2 *still* beats C + OpenSSL `SHA256()` by **1.52×** because OpenSSL's one-shot API pays dynamic dispatch + context setup + byte-pack overhead on 52-byte messages; a C implementation using raw ARMv8 `<arm_neon.h>` `vsha256hq_u32` intrinsics directly on words would be faster still than both `PROOF_SHA256_SW` and OM-2.
2. **OM-2 `monons` clock floor is `114 ns` vs C vDSO `22 ns`:**
   - Static `omc` binaries invoke `clock_gettime` via `svc #0` rather than Linux vDSO `cntvct_el0`. Consequently, raw single-order timing (`raw1`) adds ~114 ns per order in OM-2 vs ~22 ns in C; batch-64 amortized timing (`b64`) is included alongside raw single-order timing to show true engine latency cleanly.
3. **Non-`isolcpus` Linux scheduler jitter:**
   - `taskset -c 5` pins execution to Cortex-X925 CPU 5 on standard Ubuntu Linux without kernel `isolcpus`/`nohz_full`, so rare OS timer interrupts appear in `raw1_max_ns` (`3–6 µs` OM-2, `2.4–26.5 µs` C).
4. **Scope of Lean 4 Proof & Engine Features:**
   - `proof/MatchConservation.lean` proves the clearing, conservation, solvency, priority, and non-crossing invariants over the mathematical transition model; it does not formally verify `omc`'s AArch64 code generator or the SHA-256 bit-level circuit.
   - Current scope is a single-instrument, fixed-tick (`4,096` levels), 64-trader in-memory matching/clearing core with deterministic BFT replay simulation (no TCP/FIX/ITCH wire networking, multi-instrument cross-margining, or persistent WAL yet).
5. **Raw Evidence Files:** See [`om2_bench.txt`](om2_bench.txt), [`c_bench.txt`](c_bench.txt), [`py_bench.txt`](py_bench.txt), [`spark_verify.txt`](spark_verify.txt), [`results.json`](results.json), and [`SHA256SUMS.txt`](SHA256SUMS.txt).
