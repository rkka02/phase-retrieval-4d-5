/-
Auxiliary exact lemmas for the analytic extraction campaign.

This file contains no project-specific axiom.  It packages the algebraic
covariance of the secant form, the exact unit-circle parametrization used in
the escape family, and an elementary first-order uniqueness principle.  These
are the low-risk ingredients needed before the compactness part of
`escape_extraction`.
-/
import PhaseRetrieval.JetIdentity
import PhaseRetrieval.EvenEscape

namespace PhaseRetrieval

open Polynomial

/-- Evaluation of a real degree-zero polynomial at a complex point. -/
lemma evalC_C (z : ℂ) (a : ℝ) :
    evalC z (Polynomial.C a) = (a : ℂ) := by
  unfold evalC
  simp

/-- `evalC` is real-linear in the polynomial argument. -/
lemma evalC_smul (z : ℂ) (a : ℝ) (P : Polynomial ℝ) :
    evalC z (a • P) = (a : ℂ) * evalC z P := by
  rw [smul_eq_C_mul, evalC_mul, evalC_C]

/-- The secant form is alternating. -/
theorem delta_self (z : ℂ) (U : Polynomial ℝ) :
    Delta z U U = 0 := by
  unfold Delta
  rw [evalC_conj, Complex.mul_conj]
  simp

/-- Swapping the two polynomial arguments changes the sign of `Delta`. -/
theorem delta_swap (z : ℂ) (U V : Polynomial ℝ) :
    Delta z V U = -Delta z U V := by
  unfold Delta
  rw [evalC_conj, evalC_conj]
  have hconj :
      evalC z V * starRingEnd ℂ (evalC z U) =
        starRingEnd ℂ (evalC z U * starRingEnd ℂ (evalC z V)) := by
    simp [map_mul, mul_comm]
  rw [hconj]
  simp
  ring

/-- Additivity of `Delta` in the first polynomial argument. -/
theorem delta_add_left (z : ℂ) (U V W : Polynomial ℝ) :
    Delta z (U + V) W = Delta z U W + Delta z V W := by
  simp [Delta, evalC_add, add_mul]

/-- Additivity of `Delta` in the second polynomial argument. -/
theorem delta_add_right (z : ℂ) (U V W : Polynomial ℝ) :
    Delta z U (V + W) = Delta z U V + Delta z U W := by
  simp [Delta, evalC_add, mul_add]

/-- Real homogeneity of `Delta` in the first polynomial argument. -/
theorem delta_smul_left (z : ℂ) (a : ℝ) (U V : Polynomial ℝ) :
    Delta z (a • U) V = a * Delta z U V := by
  simp [Delta, evalC_smul, Complex.mul_im] <;> ring

/-- Real homogeneity of `Delta` in the second polynomial argument. -/
theorem delta_smul_right (z : ℂ) (a : ℝ) (U V : Polynomial ℝ) :
    Delta z U (a • V) = a * Delta z U V := by
  simp [Delta, evalC_smul, Complex.mul_im] <;> ring

/-- Change-of-basis law for the alternating secant form.

This is the exact identity needed to transport all secant equations through
Gram--Schmidt: the form is multiplied by the determinant of the real
`2 × 2` change-of-basis matrix. -/
theorem delta_transform (z : ℂ) (a b c e : ℝ)
    (U V : Polynomial ℝ) :
    Delta z (a • U + b • V) (c • U + e • V) =
      (a * e - b * c) * Delta z U V := by
  calc
    Delta z (a • U + b • V) (c • U + e • V) =
        (Delta z (a • U) (c • U) + Delta z (a • U) (e • V)) +
        (Delta z (b • V) (c • U) + Delta z (b • V) (e • V)) := by
      rw [delta_add_left, delta_add_right, delta_add_right]
    _ = (a * e - b * c) * Delta z U V := by
      simp only [delta_smul_left, delta_smul_right, delta_self,
        mul_zero, add_zero, zero_add]
      rw [delta_swap]
      ring

/-- The escape parameter `zeta c = c + i√(1-c²)` is exactly the point
`exp(i arccos c)` on the upper unit semicircle. -/
theorem zeta_eq_exp {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    zeta c = Complex.exp (((Real.arccos c : ℝ) : ℂ) * Complex.I) := by
  unfold zeta
  rw [Complex.exp_ofReal_mul_I]
  apply Complex.ext
  · simp [Real.cos_arccos (by linarith : -1 ≤ c) hc1]
  · simp [Real.sin_arccos]

/-- A coefficient dominated by a quadratic remainder at every sufficiently
small positive scale must vanish.

This is an elementary substitute for a limit argument at the end of a
first-order comparison. -/
theorem eq_zero_of_abs_mul_le_sq
    {c K δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hK : 0 ≤ K)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → |δ * c| ≤ K * δ ^ 2) :
    c = 0 := by
  by_contra hc
  have hcabs : 0 < |c| := abs_pos.mpr hc
  by_cases hK0 : K = 0
  · have hh := h δ₀ hδ₀ le_rfl
    rw [hK0, zero_mul] at hh
    have habs : |δ₀ * c| = 0 := le_antisymm hh (abs_nonneg _)
    have hz : δ₀ * c = 0 := abs_eq_zero.mp habs
    exact hc ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hδ₀))
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    let δ : ℝ := min (δ₀ / 2) (|c| / (2 * K))
    have hδpos : 0 < δ := by
      dsimp [δ]
      exact lt_min (by linarith)
        (div_pos hcabs (mul_pos (by norm_num) hKpos))
    have hδle : δ ≤ δ₀ := by
      calc
        δ ≤ δ₀ / 2 := min_le_left _ _
        _ ≤ δ₀ := by linarith
    have hh := h δ hδpos hδle
    have habs : |δ * c| = δ * |c| := by
      rw [abs_mul, abs_of_pos hδpos]
    rw [habs, pow_two] at hh
    have hmain : |c| ≤ K * δ := by
      nlinarith
    have hδsmall : δ ≤ |c| / (2 * K) := min_le_right _ _
    have hsmall : K * δ ≤ |c| / 2 := by
      calc
        K * δ ≤ K * (|c| / (2 * K)) :=
          mul_le_mul_of_nonneg_left hδsmall hK
        _ = |c| / 2 := by field_simp [ne_of_gt hKpos]
    linarith

end PhaseRetrieval