#!/usr/bin/env bash
set -uo pipefail

if [[ $# -lt 1 || $# -gt 3 ]]; then
  echo "usage: $0 GENERATED_FRAME_DIR [realroots|msolve] [LOG_DIR]" >&2
  exit 64
fi

SYSTEM_ROOT=$(cd "$1" && pwd)
ENGINE=${2:-realroots}
LOG_DIR=${3:-"$SYSTEM_ROOT/logs_m2_${ENGINE}"}
mkdir -p "$LOG_DIR"

if ! command -v M2 >/dev/null 2>&1; then
  echo "M2 is not on PATH" >&2
  exit 127
fi
case "$ENGINE" in
  realroots) script_name=verify_realroots.m2 ;;
  msolve)    script_name=verify_msolve.m2 ;;
  *) echo "engine must be realroots or msolve" >&2; exit 64 ;;
esac

summary="$LOG_DIR/summary.tsv"
printf 'chart\texit_code\tdimension\treal_count\tstatus\telapsed_seconds\n' > "$summary"
overall=0
shopt -s nullglob
charts=("$SYSTEM_ROOT"/charts/chart_*)
if (( ${#charts[@]} == 0 )); then
  echo "no chart directories under $SYSTEM_ROOT/charts" >&2
  exit 66
fi

for chart_dir in "${charts[@]}"; do
  chart=$(basename "$chart_dir")
  script="$chart_dir/$script_name"
  log="$LOG_DIR/$chart.log"
  start=$(date +%s)
  M2 --script "$script" >"$log" 2>&1
  code=$?
  elapsed=$(( $(date +%s) - start ))
  dimension=$(grep -E '^DIMENSION=' "$log" | tail -1 | cut -d= -f2- || true)
  real_count=$(grep -E '^REAL_COUNT=' "$log" | tail -1 | cut -d= -f2- || true)
  status=$(grep -E '^STATUS=' "$log" | tail -1 | cut -d= -f2- || true)
  [[ -n "$dimension" ]] || dimension=NA
  [[ -n "$real_count" ]] || real_count=NA
  [[ -n "$status" ]] || status=NO_STATUS_MARKER
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$chart" "$code" "$dimension" "$real_count" "$status" "$elapsed" >> "$summary"
  printf '%-10s exit=%-3s dim=%-4s real=%-4s %s (%ss)\n' "$chart" "$code" "$dimension" "$real_count" "$status" "$elapsed"
  if [[ $code -ne 0 || "$status" != PASS_NO_REAL_ROOTS ]]; then
    overall=1
  fi
done

if [[ $overall -eq 0 ]]; then
  echo "ALL_CHARTS_PASS"
else
  echo "NOT_ALL_CHARTS_PASS" >&2
fi
exit "$overall"
