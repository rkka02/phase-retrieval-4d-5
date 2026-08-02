/-
Plücker decomposability for 2-vectors (Campaign B, SC-3, step ①).

An antisymmetric matrix over `ℂ` whose entries satisfy the three-term
Grassmann–Plücker relations and which is not identically zero is the minor
matrix of a pair of vectors, and the pair's coefficient polynomials are
linearly independent.  The construction is the classical pivot chart: with
`c := P a₀ b₀ ≠ 0`, put `U a := P a a₀` and `V a := P a b₀ / c`; the
three-term relation at `(a, b, a₀, b₀)` is exactly the required identity.

No custom axioms.
-/
import PhaseRetrieval.Defs

open Polynomial

namespace PhaseRetrieval

noncomputable section

variable {ι : Type*}

/-- Three-term Grassmann–Plücker relation for an antisymmetric array. -/
def PluckerRel (P : ι → ι → ℂ) : Prop :=
  ∀ a b c e : ι, P a b * P c e - P a c * P b e + P a e * P b c = 0

/-- **Plücker decomposability.**  A nonzero antisymmetric array satisfying
the three-term relations is a minor array `P a b = U a * V b - U b * V a`,
with a normalized pivot: `U a₀ = 0`, `V a₀ = 1`. -/
theorem plucker_decompose {P : ι → ι → ℂ}
    (hanti : ∀ a b, P a b = -P b a) (hpl : PluckerRel P)
    {a₀ b₀ : ι} (hc : P a₀ b₀ ≠ 0) :
    ∃ U V : ι → ℂ,
      (∀ a b, P a b = U a * V b - U b * V a) ∧
      U a₀ = 0 ∧ V a₀ = 1 ∧ U b₀ = -(P a₀ b₀) ∧ V b₀ = 0 := by
  have hdiag : ∀ a, P a a = 0 := by
    intro a
    have h := hanti a a
    have h2 : (2 : ℂ) * P a a = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  refine ⟨fun a => P a a₀, fun a => P a b₀ / P a₀ b₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    show P a b = P a a₀ * (P b b₀ / P a₀ b₀) - P b a₀ * (P a b₀ / P a₀ b₀)
    have h3 := hpl a b a₀ b₀
    field_simp
    linear_combination h3
  · show P a₀ a₀ = 0
    exact hdiag a₀
  · show P a₀ b₀ / P a₀ b₀ = 1
    exact div_self hc
  · show P b₀ a₀ = -(P a₀ b₀)
    rw [hanti b₀ a₀]
  · show P b₀ b₀ / P a₀ b₀ = 0
    rw [hdiag b₀, zero_div]

/-- The coefficient-vector polynomial over `ℂ` (mirror of `polyVec`). -/
def polyVecC {d : ℕ} (x : Fin d → ℂ) : Polynomial ℂ :=
  ∑ i : Fin d, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)

lemma polyVecC_natDegree_le {d : ℕ} (x : Fin d → ℂ) :
    (polyVecC x).natDegree ≤ d - 1 := by
  unfold polyVecC
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨by omega, ?_⟩
  intro i _
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  simp only [Polynomial.natDegree_C, Polynomial.natDegree_pow,
    Polynomial.natDegree_X, zero_add, mul_one]
  have := i.isLt
  omega

lemma polyVecC_coeff_lt {d : ℕ} (x : Fin d → ℂ) (i : Fin d) :
    (polyVecC x).coeff (i : ℕ) = x i := by
  unfold polyVecC
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hji
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h
    · exfalso
      exact hji (Fin.ext (by omega))
    · exact mul_zero _
  · intro hnotmem
    exact absurd (Finset.mem_univ i) hnotmem

/-- Evaluation of the coefficient polynomial as a finite power sum. -/
lemma polyVecC_aeval {d : ℕ} (x : Fin d → ℂ) (z : ℂ) :
    Polynomial.aeval z (polyVecC x) = ∑ i : Fin d, x i * z ^ (i : ℕ) := by
  unfold polyVecC
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  simp

/-- Independence of the two coefficient polynomials from one nonzero
`2×2` minor. -/
lemma polyVecC_pair_independent {d : ℕ} {U V : Fin d → ℂ}
    {a b : Fin d} (hminor : U a * V b - U b * V a ≠ 0) :
    LinearIndependent ℂ ![polyVecC U, polyVecC V] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hcoeffa := congrArg (fun p => p.coeff (a : ℕ)) hst
  have hcoeffb := congrArg (fun p => p.coeff (b : ℕ)) hst
  simp only [Polynomial.coeff_add, Polynomial.coeff_smul,
    polyVecC_coeff_lt, Polynomial.coeff_zero, smul_eq_mul] at hcoeffa hcoeffb
  -- Cramer: the nonzero minor inverts the 2×2 system at coordinates a, b
  constructor
  · have h1 : s * (U a * V b - U b * V a) = 0 := by
      linear_combination V b * hcoeffa - V a * hcoeffb
    exact (mul_eq_zero.mp h1).resolve_right hminor
  · have h2 : t * (U a * V b - U b * V a) = 0 := by
      linear_combination (-(U b)) * hcoeffa + U a * hcoeffb
    exact (mul_eq_zero.mp h2).resolve_right hminor

end

end PhaseRetrieval
