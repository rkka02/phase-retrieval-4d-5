/-
A concrete algebraic model for the K-ring of complex projective space.

Topological K-theory computes
  K⁰(CPⁿ) ≅ ℤ[μ]/(μ^(n+1)).
This file formalizes the ring on the right as an `AdjoinRoot`, together with
its canonical power-basis coordinates and coefficientwise rationalization.
It then places the paper's class `Θ_d` in the rational version of this ring
and proves the final non-integrality contradiction there.

This does not yet prove the topological computation K⁰(CPⁿ) ≅ ...; it gives
the exact target ring and removes the earlier coefficient-vector surrogate
from the final arithmetic endpoint.  No custom axioms are used.
-/
import Mathlib.RingTheory.AdjoinRoot
import PhaseRetrieval.SpinorObstruction

open Polynomial

namespace PhaseRetrieval

noncomputable section

/-- The relation defining the standard projective-space K-ring model. -/
def projectiveKRelation (R : Type*) [CommRing R] (n : ℕ) : Polynomial R :=
  Polynomial.X ^ (n + 1)

/-- The concrete ring `R[μ]/(μ^(n+1))`. -/
abbrev ProjectiveKRing (R : Type*) [CommRing R] (n : ℕ) :=
  AdjoinRoot (projectiveKRelation R n)

/-- The distinguished nilpotent generator `μ`. -/
def projectiveMu (R : Type*) [CommRing R] (n : ℕ) : ProjectiveKRing R n :=
  AdjoinRoot.root (projectiveKRelation R n)

@[simp]
theorem projectiveKRelation_monic (R : Type*) [CommRing R] (n : ℕ) :
    (projectiveKRelation R n).Monic := by
  exact Polynomial.monic_X_pow _

@[simp]
theorem projectiveMu_pow_succ (R : Type*) [CommRing R] (n : ℕ) :
    projectiveMu R n ^ (n + 1) = 0 := by
  have h := AdjoinRoot.eval₂_root (projectiveKRelation R n)
  simpa [projectiveKRelation, projectiveMu] using h

/-- The coefficient of `μ^j` in the unique representative of degree at most
`n`.  Coefficients above `n` are zero. -/
def projectiveKCoord {R : Type*} [CommRing R] {n : ℕ}
    (x : ProjectiveKRing R n) (j : ℕ) : R :=
  (AdjoinRoot.modByMonicHom (projectiveKRelation_monic R n) x).coeff j

/-- Coefficientwise construction of a polynomial from a bounded vector. -/
def truncationPolynomial {R : Type*} [Semiring R] {N : ℕ}
    (x : Fin N → R) : Polynomial R :=
  ∑ j : Fin N, Polynomial.C (x j) * Polynomial.X ^ (j : ℕ)

lemma truncationPolynomial_natDegree_le {R : Type*} [Semiring R]
    {N : ℕ} (x : Fin N → R) :
    (truncationPolynomial x).natDegree ≤ N - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro j _
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Polynomial.natDegree_X_pow]
  omega

lemma truncationPolynomial_coeff_lt {R : Type*} [Semiring R]
    {N : ℕ} (x : Fin N → R) (j : Fin N) :
    (truncationPolynomial x).coeff (j : ℕ) = x j := by
  unfold truncationPolynomial
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp

lemma truncationPolynomial_coeff_ge {R : Type*} [Semiring R]
    {N : ℕ} (x : Fin N → R) {j : ℕ} (hj : N ≤ j) :
    (truncationPolynomial x).coeff j = 0 := by
  unfold truncationPolynomial
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [if_neg]
  intro hji
  have : (i : ℕ) < N := i.isLt
  omega

/-- A representative whose degree is below the relation is already its own
canonical remainder. -/
theorem projectiveKCoord_mk_of_natDegree_lt {R : Type*} [CommRing R]
    [Nontrivial R] {n : ℕ} (p : Polynomial R)
    (hp : p.natDegree < n + 1) (j : ℕ) :
    projectiveKCoord (AdjoinRoot.mk (projectiveKRelation R n) p) j =
      p.coeff j := by
  unfold projectiveKCoord
  rw [AdjoinRoot.modByMonicHom_mk]
  have hdeg : p.degree < (projectiveKRelation R n).degree := by
    by_cases hzero : p = 0
    · simp [hzero, projectiveKRelation]
    · rw [Polynomial.degree_eq_natDegree hzero,
        show (projectiveKRelation R n).degree = (n + 1 : ℕ) by
          simp [projectiveKRelation]]
      exact_mod_cast hp
  rw [(Polynomial.modByMonic_eq_self_iff
    (projectiveKRelation_monic R n)).2 hdeg]

/-- The canonical rationalization homomorphism
`ℤ[μ]/(μ^(n+1)) → ℚ[μ]/(μ^(n+1))`. -/
def projectiveKRationalize (n : ℕ) :
    ProjectiveKRing ℤ n →+* ProjectiveKRing ℚ n :=
  AdjoinRoot.map (Int.castRingHom ℚ)
    (projectiveKRelation ℤ n) (projectiveKRelation ℚ n) (by
      rw [projectiveKRelation, projectiveKRelation]
      simp)

lemma projectiveKRationalize_mk (n : ℕ) (p : Polynomial ℤ) :
    projectiveKRationalize n
        (AdjoinRoot.mk (projectiveKRelation ℤ n) p) =
      AdjoinRoot.mk (projectiveKRelation ℚ n)
        (p.map (Int.castRingHom ℚ)) := by
  unfold projectiveKRationalize
  rw [AdjoinRoot.map, AdjoinRoot.lift_mk]
  rw [← Polynomial.eval₂_map]
  rw [← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def,
    AdjoinRoot.aeval_eq]

/-- Rationalization preserves every power-basis coordinate. -/
theorem projectiveKCoord_rationalize (n j : ℕ)
    (x : ProjectiveKRing ℤ n) :
    projectiveKCoord (projectiveKRationalize n x) j =
      (projectiveKCoord x j : ℚ) := by
  refine AdjoinRoot.induction_on x ?_
  intro p
  rw [projectiveKRationalize_mk]
  unfold projectiveKCoord
  rw [AdjoinRoot.modByMonicHom_mk,
    AdjoinRoot.modByMonicHom_mk]
  have hmap := Polynomial.map_modByMonic
    (p := p) (q := projectiveKRelation ℤ n)
    (Int.castRingHom ℚ) (projectiveKRelation_monic ℤ n)
  have hcoeff := congrArg (fun q : Polynomial ℚ => q.coeff j) hmap
  simpa [projectiveKRelation] using hcoeff.symm

/-- The polynomial representative of the paper's class `Θ_d`. -/
def thetaPolynomial (d : ℕ) : Polynomial ℚ :=
  truncationPolynomial (thetaTruncation d)

/-- The paper's class in the concrete rational projective K-ring. -/
def thetaKClass (d : ℕ) : ProjectiveKRing ℚ (d - 2) :=
  AdjoinRoot.mk (projectiveKRelation ℚ (d - 2)) (thetaPolynomial d)

lemma thetaPolynomial_natDegree_lt (d : ℕ) (hd : 2 ≤ d) :
    (thetaPolynomial d).natDegree < d - 1 := by
  unfold thetaPolynomial
  have hle := truncationPolynomial_natDegree_le (thetaTruncation d)
  omega

/-- The canonical coordinates of `thetaKClass d` are exactly `thetaCoeff`. -/
theorem thetaKClass_coord (d : ℕ) (hd : 2 ≤ d)
    (j : Fin (d - 1)) :
    projectiveKCoord (thetaKClass d) (j : ℕ) = thetaCoeff d j := by
  unfold thetaKClass
  rw [projectiveKCoord_mk_of_natDegree_lt]
  · unfold thetaPolynomial
    let j' : Fin ((d - 2) + 1) := ⟨j, by omega⟩
    simpa [thetaTruncation, j'] using
      truncationPolynomial_coeff_lt (thetaTruncation d) j'
  · simpa only [show (d - 2) + 1 = d - 1 by omega] using
      thetaPolynomial_natDegree_lt d hd

/-- **Actual quotient-ring endpoint of paper Theorem 7.3.**  For
`d = 2^s+2`, the class `Θ_d` in `ℚ[μ]/(μ^(d-1))` is not in the image of
`ℤ[μ]/(μ^(d-1))`. -/
theorem thetaKClass_not_in_rationalization (s : ℕ) (hs : 1 ≤ s) :
    ¬ ∃ x : ProjectiveKRing ℤ (2 ^ s),
      projectiveKRationalize (2 ^ s) x = thetaKClass (2 ^ s + 2) := by
  rintro ⟨x, hx⟩
  let j : Fin ((2 ^ s + 2) - 1) := ⟨2 ^ s, by omega⟩
  have hcoord := congrArg
    (fun y : ProjectiveKRing ℚ (2 ^ s) =>
      projectiveKCoord y (2 ^ s)) hx
  rw [projectiveKCoord_rationalize,
    thetaKClass_coord (2 ^ s + 2) (by omega) j] at hcoord
  exact thetaTop_not_integral s hs
    ⟨projectiveKCoord x (2 ^ s), hcoord.symm⟩

end

end PhaseRetrieval