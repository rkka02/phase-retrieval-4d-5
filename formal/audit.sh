#!/usr/bin/env bash
# Strict audit — adopted from 008/review4 `audit_strict.sh` (M6), with the
# v2.0 whitelist: BOTH former project-internal axioms have been DISCHARGED —
# `ax_escape_extraction` (v1.1, analytic) is now the theorem
# `escape_extraction` (ExtractionLimit.lean, Campaign A) and
# `ax_strong_completion` (geometric) is now the theorem `strong_completion`
# (StrongCompletion.lean, Campaign B).  Exactly the two classical literature
# packages remain; the whole even-dimensional existence pipeline
# (even_escape_separator, propagation, strong_completion, escape_extraction)
# must be axiom-free end to end.
set -euo pipefail

root="$(cd "$(dirname "$0")" && pwd)"
cd "$root"

command -v lake >/dev/null 2>&1 || {
  echo "error: lake is not on PATH" >&2
  exit 127
}
command -v rg >/dev/null 2>&1 || {
  echo "error: ripgrep (rg) is not on PATH" >&2
  exit 127
}

log_dir="${AUDIT_LOG_DIR:-audit-logs}"
mkdir -p "$log_dir"

printf '== pinned toolchain ==\n'
lake env lean --version | tee "$log_dir/lean-version.txt"

printf '\n== build ==\n'
lake build 2>&1 | tee "$log_dir/lake-build.txt"

printf '\n== forbidden proof/declaration shortcuts ==\n'
forbidden='\b(sorry|admit|native_decide|unsafe|extern|opaque|constant)\b'
if rg -n "$forbidden" PhaseRetrieval PhaseRetrieval.lean AxiomAudit.lean; then
  echo "forbidden token found" >&2
  exit 1
fi
echo "none"

printf '\n== custom axiom declarations ==\n'
actual_axioms="$({
  rg --no-filename -o '^[[:space:]]*axiom[[:space:]]+[A-Za-z0-9_]+' \
    PhaseRetrieval PhaseRetrieval.lean AxiomAudit.lean || true
} | sed -E 's/^[[:space:]]*axiom[[:space:]]+//' | LC_ALL=C sort -u)"
expected_axioms="$(printf '%s\n' \
  ax_odd_catalan_real_section \
  ax_parity_kernel | LC_ALL=C sort)"
printf '%s\n' "$actual_axioms" | tee "$log_dir/custom-axioms.txt"
if [[ "$actual_axioms" != "$expected_axioms" ]]; then
  echo "custom axiom whitelist mismatch" >&2
  diff -u <(printf '%s\n' "$expected_axioms") <(printf '%s\n' "$actual_axioms") || true
  exit 1
fi

# Run #print axioms separately, then inspect only project-local axiom names.
audit_theorem() {
  local theorem="$1"
  shift
  local expected=("$@")
  local safe_name="${theorem//./_}"
  local src="$log_dir/${safe_name}.lean"
  local out="$log_dir/${safe_name}.axioms.txt"

  cat > "$src" <<LEAN
import PhaseRetrieval
#print axioms $theorem
LEAN
  lake env lean "$src" 2>&1 | tee "$out"

  local actual
  actual="$({ rg -o 'PhaseRetrieval\.ax_[A-Za-z0-9_]+' "$out" || true; } \
    | sed 's/^PhaseRetrieval\.//' | LC_ALL=C sort -u)"
  local wanted
  wanted="$(printf '%s\n' "${expected[@]:-}" | sed '/^$/d' | LC_ALL=C sort -u)"

  if [[ "$actual" != "$wanted" ]]; then
    echo "axiom dependency mismatch for $theorem" >&2
    diff -u <(printf '%s\n' "$wanted") <(printf '%s\n' "$actual") || true
    exit 1
  fi
}

printf '\n== theorem-level custom axiom dependencies ==\n'
audit_theorem PhaseRetrieval.classification \
  ax_parity_kernel
audit_theorem PhaseRetrieval.separator_existence \
  ax_odd_catalan_real_section
audit_theorem PhaseRetrieval.propagation
audit_theorem PhaseRetrieval.even_escape_separator

for theorem in \
  PhaseRetrieval.even_escape_eventually \
  PhaseRetrieval.thetaKClass_not_integral \
  PhaseRetrieval.escape_extraction \
  PhaseRetrieval.strong_completion \
  PhaseRetrieval.line_bpf \
  PhaseRetrieval.plucker_decompose \
  PhaseRetrieval.escape_algebraic \
  PhaseRetrieval.natDegree_wronskian_le \
  PhaseRetrieval.two_le_rootMultiplicity_of_nonneg \
  PhaseRetrieval.jet_identity \
  PhaseRetrieval.coeff_abs_le_of_squareNode_values \
  PhaseRetrieval.sum_abs_coeff_le_of_squareNode_values \
  PhaseRetrieval.delta_transform \
  PhaseRetrieval.zeta_eq_exp \
  PhaseRetrieval.eq_zero_of_abs_mul_le_sq \
  PhaseRetrieval.paired_limit_values_vanish \
  PhaseRetrieval.escape_contradiction_of_limit_data \
  PhaseRetrieval.thetaTop_not_integral \
  PhaseRetrieval.thetaTop_binomial_collapse \
  PhaseRetrieval.thetaTop_integral_iff_not_pow_two \
  PhaseRetrieval.thetaCoeff_truncated_integral_iff_not_pow_two \
  PhaseRetrieval.thetaTruncation_not_integral \
  PhaseRetrieval.spinorClass_identification_impossible \
  PhaseRetrieval.totalIntensity_pos \
  PhaseRetrieval.eq_zero_of_all_amplitudes_zero \
  PhaseRetrieval.catalan_two_adic_valuation \
  PhaseRetrieval.detDegree_two_adic_valuation \
  PhaseRetrieval.zeroFlip \
  PhaseRetrieval.deltaC_eq_zero_forall_dependent \
  PhaseRetrieval.frameFromSeparator \
  PhaseRetrieval.doubling
do
  audit_theorem "$theorem"
done

printf '\nAudit passed. Logs: %s\n' "$log_dir"
