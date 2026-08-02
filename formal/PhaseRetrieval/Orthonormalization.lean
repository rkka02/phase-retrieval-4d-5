/-
Orthonormal representatives of polynomial two-planes.

The escape proof must compactify planes, not separately normalized vectors.
This module places coefficient vectors in the Euclidean `L2` space, applies
Gram--Schmidt, and transports the result back to polynomials.  The secant
form changes only by the determinant of the real change-of-basis matrix, so
all vanishing equations are preserved.

No project-specific axioms are used here.
-/
import PhaseRetrieval.ExtractionSupport
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

open Polynomial

namespace PhaseRetrieval

noncomputable section

/-- `polyVec` respects addition. -/
@[simp] theorem polyVec_add {d : ℕ} (x y : Fin d → ℝ) :
    polyVec (x + y) = polyVec x + polyVec y := by
  unfold polyVec
  simp only [Pi.add_apply, Polynomial.C_add, add_mul,
    Finset.sum_add_distrib]

/-- `polyVec` respects real scalar multiplication. -/
@[simp] theorem polyVec_smul {d : ℕ} (a : ℝ) (x : Fin d → ℝ) :
    polyVec (a • x) = a • polyVec x := by
  unfold polyVec
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [Polynomial.smul_eq_C_mul]
  ring

/-- The coefficient-to-polynomial map as a linear map. -/
noncomputable def polyVecLinear (d : ℕ) :
    (Fin d → ℝ) →ₗ[ℝ] Polynomial ℝ where
  toFun := polyVec
  map_add' := polyVec_add
  map_smul' := polyVec_smul

@[simp] theorem polyVecLinear_apply {d : ℕ} (x : Fin d → ℝ) :
    polyVecLinear d x = polyVec x := rfl

theorem polyVecLinear_injective (d : ℕ) :
    Function.Injective (polyVecLinear d) := by
  intro x y h
  exact polyVec_injective_on x y h

/-- Euclidean coefficient space. -/
abbrev CoeffEuclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Put a coefficient vector in its Euclidean `L2` model. -/
def toCoeffEuclidean {d : ℕ} (x : Fin d → ℝ) : CoeffEuclidean d :=
  WithLp.toLp 2 x

/-- The ordered coefficient pair in Euclidean space.  It is defined as the
image of the raw pair under the canonical `WithLp` linear equivalence, so
linearity and independence transport without any representation conversion. -/
def pairEuclidean {d : ℕ} (x y : Fin d → ℝ) :
    Fin 2 → CoeffEuclidean d :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap ∘ ![x, y]

@[simp] theorem pairEuclidean_zero {d : ℕ} (x y : Fin d → ℝ) :
    pairEuclidean x y 0 = toCoeffEuclidean x := rfl

@[simp] theorem pairEuclidean_one {d : ℕ} (x y : Fin d → ℝ) :
    pairEuclidean x y 1 = toCoeffEuclidean y := rfl

/-- Gram--Schmidt-normalized ordered pair. -/
def normalizedEuclidean {d : ℕ} (x y : Fin d → ℝ) :
    Fin 2 → CoeffEuclidean d :=
  InnerProductSpace.gramSchmidtNormed ℝ (pairEuclidean x y)

/-- Return a normalized Euclidean vector to plain coefficient coordinates. -/
def normalizedCoeff {d : ℕ} (x y : Fin d → ℝ)
    (n : Fin 2) : Fin d → ℝ :=
  fun i => normalizedEuclidean x y n i

/-- Polynomial independence implies independence of the Euclidean coefficient
pair. -/
theorem pairEuclidean_linearIndependent {d : ℕ} (x y : Fin d → ℝ)
    (hlin : LinearIndependent ℝ ![polyVec x, polyVec y]) :
    LinearIndependent ℝ (pairEuclidean x y) := by
  have hraw : LinearIndependent ℝ ![x, y] := by
    apply LinearIndependent.of_comp (polyVecLinear d)
    convert hlin using 1
    funext i
    fin_cases i <;> rfl
  have hmap := hraw.map'
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
    (LinearMap.ker_eq_bot.mpr
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective)
  change LinearIndependent ℝ
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap ∘ ![x, y])
  exact hmap

/-- The normalized pair is orthonormal. -/
theorem normalizedEuclidean_orthonormal {d : ℕ} (x y : Fin d → ℝ)
    (hlin : LinearIndependent ℝ ![polyVec x, polyVec y]) :
    Orthonormal ℝ (normalizedEuclidean x y) := by
  exact InnerProductSpace.gramSchmidtNormed_orthonormal
    (pairEuclidean_linearIndependent x y hlin)

/-- Every coordinate of an orthonormal representative lies in `[-1,1]`. -/
theorem normalizedCoeff_abs_le_one {d : ℕ} (x y : Fin d → ℝ)
    (hlin : LinearIndependent ℝ ![polyVec x, polyVec y])
    (n : Fin 2) (i : Fin d) :
    |normalizedCoeff x y n i| ≤ 1 := by
  have hpair := pairEuclidean_linearIndependent x y hlin
  have hnorm : ‖normalizedEuclidean x y n‖ = 1 :=
    InnerProductSpace.gramSchmidtNormed_unit_length n hpair
  have hcoord := PiLp.norm_apply_le (normalizedEuclidean x y n) i
  have hcoord' : |normalizedEuclidean x y n i| ≤
      ‖normalizedEuclidean x y n‖ := by
    simpa [Real.norm_eq_abs] using hcoord
  rw [hnorm] at hcoord'
  exact hcoord'

/-- The normalized coefficient polynomials remain linearly independent. -/
theorem normalizedPoly_linearIndependent {d : ℕ} (x y : Fin d → ℝ)
    (hlin : LinearIndependent ℝ ![polyVec x, polyVec y]) :
    LinearIndependent ℝ
      (fun n : Fin 2 => polyVec (normalizedCoeff x y n)) := by
  have hpair := pairEuclidean_linearIndependent x y hlin
  have hnorm : LinearIndependent ℝ (normalizedEuclidean x y) :=
    InnerProductSpace.gramSchmidtNormed_linearIndependent hpair
  have hraw := hnorm.map'
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
    (LinearMap.ker_eq_bot.mpr
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).injective)
  have hpoly := hraw.map' (polyVecLinear d)
    (LinearMap.ker_eq_bot.mpr (polyVecLinear_injective d))
  change LinearIndependent ℝ
    (fun n : Fin 2 => polyVec (WithLp.ofLp (normalizedEuclidean x y n)))
  exact hpoly

/-- The range of a two-vector family is the corresponding unordered pair. -/
theorem range_pairEuclidean {d : ℕ} (x y : Fin d → ℝ) :
    Set.range (pairEuclidean x y) =
      {toCoeffEuclidean x, toCoeffEuclidean y} := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- Every normalized vector is a real linear combination of the original
pair. -/
theorem normalizedEuclidean_mem_span {d : ℕ} (x y : Fin d → ℝ)
    (n : Fin 2) :
    normalizedEuclidean x y n ∈
      Submodule.span ℝ {toCoeffEuclidean x, toCoeffEuclidean y} := by
  have hspan :
      Submodule.span ℝ (Set.range (normalizedEuclidean x y)) =
        Submodule.span ℝ (Set.range (pairEuclidean x y)) := by
    calc
      Submodule.span ℝ (Set.range (normalizedEuclidean x y)) =
          Submodule.span ℝ
            (Set.range (InnerProductSpace.gramSchmidt ℝ
              (pairEuclidean x y))) :=
        InnerProductSpace.span_gramSchmidtNormed_range
          (pairEuclidean x y)
      _ = Submodule.span ℝ (Set.range (pairEuclidean x y)) :=
        InnerProductSpace.span_gramSchmidt ℝ (pairEuclidean x y)
  have hm : normalizedEuclidean x y n ∈
      Submodule.span ℝ (Set.range (normalizedEuclidean x y)) :=
    Submodule.subset_span (Set.mem_range_self n)
  rw [hspan, range_pairEuclidean] at hm
  exact hm

/-- Coefficientwise form of the preceding span statement. -/
theorem exists_normalizedCoeff_eq {d : ℕ} (x y : Fin d → ℝ)
    (n : Fin 2) :
    ∃ a b : ℝ, a • x + b • y = normalizedCoeff x y n := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp
    (normalizedEuclidean_mem_span x y n)
  refine ⟨a, b, ?_⟩
  funext i
  have hi := congrArg (fun v : CoeffEuclidean d => v i) hab
  simpa [toCoeffEuclidean, normalizedCoeff, Pi.smul_apply] using hi

/-- A secant equation on the original plane remains zero for its normalized
orthonormal representative. -/
theorem delta_normalized_zero_of_delta_zero {d : ℕ} (x y : Fin d → ℝ)
    (z : ℂ) (hz : Delta z (polyVec x) (polyVec y) = 0) :
    Delta z (polyVec (normalizedCoeff x y 0))
      (polyVec (normalizedCoeff x y 1)) = 0 := by
  obtain ⟨a, b, h0⟩ := exists_normalizedCoeff_eq x y 0
  obtain ⟨c, e, h1⟩ := exists_normalizedCoeff_eq x y 1
  have hp0 :
      polyVec (normalizedCoeff x y 0) =
        a • polyVec x + b • polyVec y := by
    rw [← h0, polyVec_add, polyVec_smul, polyVec_smul]
  have hp1 :
      polyVec (normalizedCoeff x y 1) =
        c • polyVec x + e • polyVec y := by
    rw [← h1, polyVec_add, polyVec_smul, polyVec_smul]
  rw [hp0, hp1, delta_transform, hz, mul_zero]

end

end PhaseRetrieval