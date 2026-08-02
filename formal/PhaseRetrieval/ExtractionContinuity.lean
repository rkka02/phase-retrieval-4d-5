/-
Continuity lemmas for passage to the resonant limit.

The rotating secant equation is a finite sum in the coefficient coordinates
and the rotating point.  We expose that finite expression directly, avoiding
any hidden appeal to continuity of a polynomial whose coefficients also
vary.

No project-specific axioms are used here.
-/
import PhaseRetrieval.FailureSequence

open Filter
open scoped Topology

namespace PhaseRetrieval

noncomputable section

/-- Coefficients represented by the first member of a Euclidean pair. -/
def coeffPairLeft {d : ℕ} (p : CoeffPair d) : Fin d → ℝ :=
  fun i => p.1 i

/-- Coefficients represented by the second member of a Euclidean pair. -/
def coeffPairRight {d : ℕ} (p : CoeffPair d) : Fin d → ℝ :=
  fun i => p.2 i

/-- The rotating secant form, with the rotation and coefficient pair bundled
into one argument. -/
def rotatedDeltaCoeff {d : ℕ} (s : ℝ) (q : ℝ × CoeffPair d) : ℝ :=
  Delta ((zeta q.1) * (s : ℂ))
    (polyVec (coeffPairLeft q.2))
    (polyVec (coeffPairRight q.2))

/-- The upper-semicircle parametrization is continuous. -/
theorem continuous_zeta : Continuous zeta := by
  have h : Continuous (fun c : ℝ =>
      (c : ℂ) + Complex.I * ((Real.sqrt (1 - c ^ 2) : ℝ) : ℂ)) := by
    fun_prop
  convert h using 1
  funext c
  apply Complex.ext <;> simp [zeta, Complex.mul_re, Complex.mul_im]

/-- The rotating secant form is continuous jointly in the rotation and both
coefficient vectors. -/
theorem continuous_rotatedDeltaCoeff {d : ℕ} (s : ℝ) :
    Continuous (rotatedDeltaCoeff (d := d) s) := by
  let z : ℝ × CoeffPair d → ℂ :=
    fun q => (zeta q.1) * (s : ℂ)
  have hz : Continuous z := by
    dsimp [z]
    exact (continuous_zeta.comp continuous_fst).mul continuous_const
  have hzstar : Continuous (fun q => starRingEnd ℂ (z q)) :=
    continuous_star.comp hz
  have hproj : ∀ k : Fin d, Continuous (fun v : CoeffEuclidean d => v k) := by
    intro k
    fun_prop
  have hleft : Continuous (fun q : ℝ × CoeffPair d =>
      ∑ k : Fin d, ((coeffPairLeft q.2 k : ℝ) : ℂ) * z q ^ (k : ℕ)) := by
    apply continuous_finsetSum Finset.univ
    intro k _
    have hk : Continuous (fun q : ℝ × CoeffPair d => coeffPairLeft q.2 k) :=
      (hproj k).comp (continuous_fst.comp continuous_snd)
    exact (Complex.continuous_ofReal.comp hk).mul (hz.pow (k : ℕ))
  have hright : Continuous (fun q : ℝ × CoeffPair d =>
      ∑ k : Fin d, ((coeffPairRight q.2 k : ℝ) : ℂ)
        * (starRingEnd ℂ (z q)) ^ (k : ℕ)) := by
    apply continuous_finsetSum Finset.univ
    intro k _
    have hk : Continuous (fun q : ℝ × CoeffPair d => coeffPairRight q.2 k) :=
      (hproj k).comp (continuous_snd.comp continuous_snd)
    exact (Complex.continuous_ofReal.comp hk).mul (hzstar.pow (k : ℕ))
  unfold rotatedDeltaCoeff Delta
  simp only [evalC_polyVec]
  exact Complex.continuous_im.comp (hleft.mul hright)

/-- Along convergent rotation and coefficient sequences, the secant values
converge to the secant value of the limits. -/
theorem rotatedDeltaCoeff_tendsto {d : ℕ} (s : ℝ)
    {c : ℕ → ℝ} {p : ℕ → CoeffPair d} {c₀ : ℝ} {p₀ : CoeffPair d}
    (hc : Tendsto c atTop (𝓝 c₀))
    (hp : Tendsto p atTop (𝓝 p₀)) :
    Tendsto (fun n => rotatedDeltaCoeff s (c n, p n)) atTop
      (𝓝 (rotatedDeltaCoeff s (c₀, p₀))) := by
  exact (continuous_rotatedDeltaCoeff (d := d) s).continuousAt.tendsto.comp
    (hc.prodMk_nhds hp)

/-- If every member of the converging sequence satisfies the rotating secant
equation, then the limiting pair satisfies the limiting equation. -/
theorem rotatedDeltaCoeff_limit_eq_zero {d : ℕ} (s : ℝ)
    {c : ℕ → ℝ} {p : ℕ → CoeffPair d} {c₀ : ℝ} {p₀ : CoeffPair d}
    (hc : Tendsto c atTop (𝓝 c₀))
    (hp : Tendsto p atTop (𝓝 p₀))
    (hzero : ∀ n, rotatedDeltaCoeff s (c n, p n) = 0) :
    rotatedDeltaCoeff s (c₀, p₀) = 0 := by
  have ht := rotatedDeltaCoeff_tendsto s hc hp
  have ht0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds
  have heq : (fun n => rotatedDeltaCoeff s (c n, p n)) =
      (fun _ : ℕ => (0 : ℝ)) := by
    funext n
    exact hzero n
  rw [heq] at ht
  exact tendsto_nhds_unique ht ht0

/-- `zeta 0` is the imaginary unit. -/
@[simp] theorem zeta_zero : zeta 0 = Complex.I := by
  apply Complex.ext <;> simp [zeta]

/-- Limiting a family of vanishing rotating secant equations at `c = 0`
produces a vanishing resonant value. -/
theorem resVal_eq_zero_of_rotated_limit {d : ℕ} (s : ℝ)
    {c : ℕ → ℝ} {p : ℕ → CoeffPair d} {p₀ : CoeffPair d}
    (hc : Tendsto c atTop (𝓝 0))
    (hp : Tendsto p atTop (𝓝 p₀))
    (hzero : ∀ n, rotatedDeltaCoeff s (c n, p n) = 0) :
    resVal (coeffPairLeft p₀) (coeffPairRight p₀) s = 0 := by
  have hlim := rotatedDeltaCoeff_limit_eq_zero s hc hp hzero
  simpa [rotatedDeltaCoeff, resVal_eq_delta_I] using hlim

end

end PhaseRetrieval