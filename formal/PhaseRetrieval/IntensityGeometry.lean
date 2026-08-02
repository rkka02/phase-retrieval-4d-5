/-
The finite-dimensional differential-geometric input to paper Section 7.

This file begins below the manifold layer.  It proves, directly from the
phase-retrieval definition, that the analysis map has trivial kernel and that
the associated total intensity is strictly positive away from the origin.
These are the exact algebraic facts used to make the frame operator positive
definite before Parseval normalization.

No custom axioms are used here.
-/
import PhaseRetrieval.Defs

namespace PhaseRetrieval

noncomputable section

/-- The complex measurement amplitude `⟨a,x⟩`, with the convention used by
`meas`. -/
def measurementAmplitude {d : ℕ} (a x : Fin d → ℂ) : ℂ :=
  ∑ i, star (a i) * x i

/-- The paper's squared intensity. -/
def intensity {d : ℕ} (a x : Fin d → ℂ) : ℝ :=
  Complex.normSq (measurementAmplitude a x)

@[simp] theorem meas_eq_norm_measurementAmplitude {d : ℕ}
    (a x : Fin d → ℂ) :
    meas a x = ‖measurementAmplitude a x‖ := by
  rfl

@[simp] theorem intensity_eq_meas_sq {d : ℕ} (a x : Fin d → ℂ) :
    intensity a x = (meas a x) ^ 2 := by
  simp [intensity, measurementAmplitude, meas, Complex.normSq_eq_norm_sq]

/-- A phase-retrievable family has no nonzero vector annihilated by every
measurement.  Equivalently, its analysis map has trivial kernel. -/
theorem eq_zero_of_all_measurements_zero {d m : ℕ}
    {A : Fin m → Fin d → ℂ} (hA : IsPhaseRetrievable A)
    {x : Fin d → ℂ} (hx : ∀ j, meas (A j) x = 0) : x = 0 := by
  have hEq : ∀ j, meas (A j) x = meas (A j) (0 : Fin d → ℂ) := by
    intro j
    simpa [meas] using hx j
  obtain ⟨ω, hω, hphase⟩ := hA x 0 hEq
  have hωne : ω ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hω
    norm_num at hω
  funext i
  have hi : ω * x i = 0 := by
    have := congrFun hphase.symm i
    simpa [Pi.smul_apply] using this
  exact (mul_eq_zero.mp hi).resolve_left hωne

/-- Amplitude version of `eq_zero_of_all_measurements_zero`. -/
theorem eq_zero_of_all_amplitudes_zero {d m : ℕ}
    {A : Fin m → Fin d → ℂ} (hA : IsPhaseRetrievable A)
    {x : Fin d → ℂ}
    (hx : ∀ j, measurementAmplitude (A j) x = 0) : x = 0 := by
  apply eq_zero_of_all_measurements_zero hA
  intro j
  simp [meas_eq_norm_measurementAmplitude, hx j]

/-- Every nonzero signal is seen by at least one measurement. -/
theorem exists_nonzero_amplitude {d m : ℕ}
    {A : Fin m → Fin d → ℂ} (hA : IsPhaseRetrievable A)
    {x : Fin d → ℂ} (hx : x ≠ 0) :
    ∃ j, measurementAmplitude (A j) x ≠ 0 := by
  by_contra h
  push_neg at h
  exact hx (eq_zero_of_all_amplitudes_zero hA h)

/-- Sum of all measured intensities.  This is the quadratic form of the
frame operator. -/
def totalIntensity {d m : ℕ} (A : Fin m → Fin d → ℂ)
    (x : Fin d → ℂ) : ℝ :=
  ∑ j, intensity (A j) x

/-- The frame-operator quadratic form is positive definite for every
phase-retrievable family. -/
theorem totalIntensity_pos {d m : ℕ}
    {A : Fin m → Fin d → ℂ} (hA : IsPhaseRetrievable A)
    {x : Fin d → ℂ} (hx : x ≠ 0) :
    0 < totalIntensity A x := by
  obtain ⟨j, hj⟩ := exists_nonzero_amplitude hA hx
  unfold totalIntensity intensity
  exact Finset.sum_pos'
    (fun i _ ↦ Complex.normSq_nonneg (measurementAmplitude (A i) x))
    ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩

end

end PhaseRetrieval
