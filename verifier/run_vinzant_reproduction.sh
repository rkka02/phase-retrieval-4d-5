#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT"
mkdir -p results

# Rebuild every exact input from the checked-in Gaussian-integer frame.
rm -rf generated/vinzant_d4_m11
python3 scripts/generate_exact.py \
  frames/vinzant_d4_m11.json \
  generated/vinzant_d4_m11 \
  --coordinates kernel --include-global \
  | tee results/vinzant_generation.stdout

python3 scripts/vinzant_sturm.py \
  --output results/vinzant_sturm.json \
  | tee results/vinzant_sturm.stdout

# Two complementary numerical attacks.  These are diagnostics, not the proof.
python3 scripts/verify_numeric.py frames/vinzant_d4_m11.json \
  --attack both --restarts 128 --steps 2000 --seed 20260801 \
  --output results/vinzant_numeric_11.json \
  | tee results/vinzant_numeric_11.stdout

# Negative control: 10 measurements are known to be insufficient in C^4.
python3 scripts/verify_numeric.py frames/vinzant_d4_m11.json \
  --drop-last 1 --attack both --restarts 128 --steps 2000 --seed 20260801 \
  --output results/vinzant_numeric_10_negative_control.json \
  | tee results/vinzant_numeric_10_negative_control.stdout

if command -v M2 >/dev/null 2>&1; then
  M2 --script macaulay2/vinzant_elimination_reproduction.m2 \
    | tee results/vinzant_m2_exact.log
  shell/run_m2_charts.sh \
    generated/vinzant_d4_m11 realroots \
    generated/vinzant_d4_m11/logs_m2_realroots
else
  echo "M2 not installed: skipped the full Gröbner/elimination replay and exact chart counts." >&2
fi
