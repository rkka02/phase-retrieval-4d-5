#!/usr/bin/env bash
set -uo pipefail

if [[ $# -lt 1 || $# -gt 3 ]]; then
  echo "usage: $0 GENERATED_FRAME_DIR [THREADS] [LOG_DIR]" >&2
  exit 64
fi
SYSTEM_ROOT=$(cd "$1" && pwd)
THREADS=${2:-8}
LOG_DIR=${3:-"$SYSTEM_ROOT/logs_msolve_direct"}
ROOT=$(cd "$(dirname "$0")/.." && pwd)
PARSER="$ROOT/scripts/parse_msolve_output.py"
mkdir -p "$LOG_DIR"

if ! command -v msolve >/dev/null 2>&1; then
  echo "msolve is not on PATH" >&2
  exit 127
fi

summary="$LOG_DIR/summary.tsv"
printf 'chart\tmsolve_exit\tparser_exit\tstatus\treal_count\telapsed_seconds\n' > "$summary"
overall=0
shopt -s nullglob
charts=("$SYSTEM_ROOT"/charts/chart_*)
if (( ${#charts[@]} == 0 )); then
  echo "no chart directories under $SYSTEM_ROOT/charts" >&2
  exit 66
fi

for chart_dir in "${charts[@]}"; do
  chart=$(basename "$chart_dir")
  input="$chart_dir/system.ms"
  output="$LOG_DIR/$chart.out"
  verbose="$LOG_DIR/$chart.verbose.log"
  parsed="$LOG_DIR/$chart.status.json"
  start=$(date +%s)
  msolve -t "$THREADS" -v 1 -P 0 -f "$input" -o "$output" >"$verbose" 2>&1
  mcode=$?
  python3 "$PARSER" "$output" > "$parsed"
  pcode=$?
  elapsed=$(( $(date +%s) - start ))
  status=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1])).get("status","UNKNOWN"))' "$parsed")
  real_count=$(python3 -c 'import json,sys; x=json.load(open(sys.argv[1])).get("real_root_count"); print("NA" if x is None else x)' "$parsed")
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$chart" "$mcode" "$pcode" "$status" "$real_count" "$elapsed" >> "$summary"
  printf '%-10s msolve=%-3s parser=%-3s real=%-4s %s (%ss)\n' "$chart" "$mcode" "$pcode" "$real_count" "$status" "$elapsed"
  if [[ $mcode -ne 0 || $pcode -ne 0 || "$status" != PASS_NO_REAL_ROOTS ]]; then
    overall=1
  fi
done

if [[ $overall -eq 0 ]]; then
  echo "ALL_CHARTS_PASS"
else
  echo "NOT_ALL_CHARTS_PASS" >&2
fi
exit "$overall"
