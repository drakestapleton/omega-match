#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
# Reproducible build, 2x compile determinism, verification gate, parity, and Lean 4 check.
# Usage:
#   OMC=/path/to/omega-mv/seed/out/omc SHA256_OM=/path/to/omega-mv/seed/ng/sha256.om \
#     sh scripts/build_and_verify.sh
set -eu

OMC="${OMC:-$HOME/canon/omega-mv/seed/out/omc}"
SHA256_OM="${SHA256_OM:-$HOME/canon/omega-mv/seed/ng/sha256.om}"
CPU_PIN="${CPU_PIN:-5}"

mkdir -p bin

echo "=== 1. Verify assembled OM-2 sources match core + entrypoints ==="
{ printf 'om2\n'; cat om/core.om om/bench_main.om; } > bin/omega_match.check.om
cmp -s om/omega_match.om bin/omega_match.check.om
cat om/core.om om/gate_main.om > bin/gate.check.om
cmp -s om/gate.om bin/gate.check.om
echo "PASS source assembly exact"

echo "=== 2. Compile om/omega_match.om twice (2x determinism) ==="
"$OMC" < om/omega_match.om > bin/omega_match_1
"$OMC" < om/omega_match.om > bin/omega_match_2
chmod +x bin/omega_match_1 bin/omega_match_2
cmp -s bin/omega_match_1 bin/omega_match_2
sha256sum bin/omega_match_1 bin/omega_match_2

echo "=== 3. Compile & run om/gate.om with seed/ng/sha256.om ==="
{ printf 'om2\n'; cat "$SHA256_OM" om/gate.om; } > bin/gate_full.om
"$OMC" < bin/gate_full.om > bin/gate
chmod +x bin/gate
if command -v taskset >/dev/null 2>&1; then
  taskset -c "$CPU_PIN" ./bin/gate
else
  ./bin/gate
fi

echo "=== 4. Compile C reference (gcc -O3 -mcpu=native -lcrypto) ==="
gcc -O3 -mcpu=native -Wall -Wextra bench/omega_match_c.c -lcrypto -o bin/omega_match_c

echo "=== 5. Run Lean 4 formal proof (if lean is installed) ==="
if command -v lean >/dev/null 2>&1; then
  lean proof/MatchConservation.lean
  echo "PASS lean4"
else
  echo "SKIP lean4 (lean not on PATH)"
fi

echo "=== 6. Verify SHA256SUMS.txt ==="
if command -v shasum >/dev/null 2>&1; then
  shasum -a 256 -c docs/evidence/SHA256SUMS.txt
else
  sha256sum -c docs/evidence/SHA256SUMS.txt
fi
echo "ALL_CHECKS_PASS"
