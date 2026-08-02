/-
A quantitative finite-dimensional interpolation bound for the analytic
extraction in Theorem 4.3.

Instead of choosing and estimating an inverse Vandermonde matrix, we use the
canonical Lagrange interpolation formula.  Each coefficient is then bounded
by the largest nodal value times an explicit finite sum of absolute values of
Lagrange-basis coefficients.

No custom axioms are used in this file.
-/
import PhaseRetrieval.Extraction
import Mathlib.LinearAlgebra.Lagrange

open Polynomial

namespace PhaseRetrieval

noncomputable section

/-- The `d - 1` positive squared interpolation nodes used in the resonance
argument: `1², 2², ..., (d-1)²`. -/
def squareNode (d : ℕ) (i : Fin (d - 1)) : ℝ :=
  ((((i : ℕ) + 1 : ℕ) : ℝ) ^ 2)

/-- The positive squared nodes are pairwise distinct. -/
theorem squareNode_injective (d : ℕ) : Function.Injective (squareNode d) := by
  intro i j hij
  apply Fin.ext
  have hsquares :
      ((((i : ℕ) : ℝ) + 1) ^ 2) = ((((j : ℕ) : ℝ) + 1) ^ 2) := by
    simpa [squareNode] using hij
  have hpositive_i : 0 ≤ (((i : ℕ) : ℝ) + 1) := by positivity
  have hpositive_j : 0 ≤ (((j : ℕ) : ℝ) + 1) := by positivity
  have hshifted : (((i : ℕ) : ℝ) + 1) = (((j : ℕ) : ℝ) + 1) :=
    (sq_eq_sq₀ hpositive_i hpositive_j).mp hsquares
  have hcast : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
  exact_mod_cast hcast

/-- The exact coefficient amplification factor of Lagrange interpolation at
`squareNode d`, for coefficient number `j`. -/
def lagrangeCoeffBound (d j : ℕ) : ℝ :=
  ∑ i : Fin (d - 1),
    |(Lagrange.basis Finset.univ (squareNode d) i).coeff j|

@[simp] theorem lagrangeCoeffBound_nonneg (d j : ℕ) :
    0 ≤ lagrangeCoeffBound d j := by
  unfold lagrangeCoeffBound
  positivity

/-- **Vandermonde/Lagrange coefficient bound.** A polynomial of degree at
most `d-2` is determined by its values at `1²,...,(d-1)²`, and every
coefficient is bounded by an explicit finite factor times a common bound on
those values. -/
theorem coeff_abs_le_of_squareNode_values {d : ℕ} (hd : 2 ≤ d)
    (R : Polynomial ℝ) (hRdeg : R.natDegree ≤ d - 2)
    (ε : ℝ) (_hε : 0 ≤ ε)
    (hval : ∀ i : Fin (d - 1), |R.eval (squareNode d i)| ≤ ε)
    (j : ℕ) :
    |R.coeff j| ≤ lagrangeCoeffBound d j * ε := by
  let s : Finset (Fin (d - 1)) := Finset.univ
  let v : Fin (d - 1) → ℝ := squareNode d
  have hinj : Set.InjOn v s := (squareNode_injective d).injOn
  have hdegree : R.degree < (s.card : WithBot ℕ) := by
    by_cases hR : R = 0
    · simp [hR, s]
    · have hnat : R.natDegree < d - 1 := by omega
      have hdeg := (natDegree_lt_iff_degree_lt hR).mp hnat
      simpa [s] using hdeg
  have hinterp :
      R = Lagrange.interpolate s v (fun i => R.eval (v i)) :=
    Lagrange.eq_interpolate hinj hdegree
  rw [hinterp, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul]
  calc
    |∑ i ∈ s, R.eval (v i) * (Lagrange.basis s v i).coeff j| ≤
        ∑ i ∈ s, |R.eval (v i) * (Lagrange.basis s v i).coeff j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s,
          |R.eval (v i)| * |(Lagrange.basis s v i).coeff j| := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_mul]
    _ ≤ ∑ i ∈ s, ε * |(Lagrange.basis s v i).coeff j| := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hval i)
        (abs_nonneg ((Lagrange.basis s v i).coeff j))
    _ = (∑ i ∈ s, |(Lagrange.basis s v i).coeff j|) * ε := by
      rw [← Finset.mul_sum]
      ring
    _ = lagrangeCoeffBound d j * ε := by
      simp [lagrangeCoeffBound, s, v]

/-- Simultaneous `ℓ¹` coefficient bound.  This is the form used to place the
rescaled correction polynomials in one fixed compact box. -/
theorem sum_abs_coeff_le_of_squareNode_values {d : ℕ} (hd : 2 ≤ d)
    (R : Polynomial ℝ) (hRdeg : R.natDegree ≤ d - 2)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hval : ∀ i : Fin (d - 1), |R.eval (squareNode d i)| ≤ ε) :
    (∑ j : Fin (d - 1), |R.coeff (j : ℕ)|) ≤
      (∑ j : Fin (d - 1), lagrangeCoeffBound d (j : ℕ)) * ε := by
  calc
    (∑ j : Fin (d - 1), |R.coeff (j : ℕ)|) ≤
        ∑ j : Fin (d - 1), lagrangeCoeffBound d (j : ℕ) * ε := by
      exact Finset.sum_le_sum fun j _ =>
        coeff_abs_le_of_squareNode_values hd R hRdeg ε hε hval (j : ℕ)
    _ = (∑ j : Fin (d - 1), lagrangeCoeffBound d (j : ℕ)) * ε := by
      rw [Finset.sum_mul]

end

end PhaseRetrieval