/-
A normalized sequence of failing rotations.

From failure at every positive scale we choose rotations `c_n` below
`1/(n+1)`, recover coefficient vectors from the polynomial witnesses, and
replace each plane by its Gram--Schmidt orthonormal representative.  The
secant equations survive this replacement by `delta_transform`.

No project-specific axioms are used here.
-/
import PhaseRetrieval.StiefelCompact
import Mathlib.Analysis.SpecificLimits.Basic

open Filter
open scoped Topology

namespace PhaseRetrieval

noncomputable section

/-- The exact failure hypothesis consumed by the extraction theorem. -/
def EscapeFailureHypothesis (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ c < ε ∧ c < 1 ∧
    ∃ U V : Polynomial ℝ,
      U.natDegree ≤ d - 1 ∧ V.natDegree ≤ d - 1 ∧
      LinearIndependent ℝ ![U, V] ∧
      ∀ j, Delta ((zeta c) * (escapePattern d j : ℂ)) U V = 0

/-- One failure witness at a prescribed scale, stored in coefficient form.
The equations are already transferred to the orthonormal representative. -/
structure NormalizedFailureDatum (d : ℕ) (ε : ℝ) where
  c : ℝ
  x : Fin d → ℝ
  y : Fin d → ℝ
  c_pos : 0 < c
  c_lt_scale : c < ε
  c_lt_one : c < 1
  independent : LinearIndependent ℝ ![polyVec x, polyVec y]
  delta_zero : ∀ j,
    Delta ((zeta c) * (escapePattern d j : ℂ))
      (polyVec (normalizedCoeff x y 0))
      (polyVec (normalizedCoeff x y 1)) = 0

/-- Every positive scale contains a normalized failure datum. -/
theorem nonempty_normalizedFailureDatum
    (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (hfail : EscapeFailureHypothesis d) :
    Nonempty (NormalizedFailureDatum d ε) := by
  rcases hfail ε hε with
    ⟨c, hcpos, hclt, hcone, U, V, hUdeg, hVdeg, hlin, hDelta⟩
  let x : Fin d → ℝ := fun i => U.coeff i
  let y : Fin d → ℝ := fun i => V.coeff i
  have hUlt : U.natDegree < d := by omega
  have hVlt : V.natDegree < d := by omega
  have hUeq : polyVec x = U := polyVec_coeff_of_natDegree_lt U hUlt
  have hVeq : polyVec y = V := polyVec_coeff_of_natDegree_lt V hVlt
  have hlinxy : LinearIndependent ℝ ![polyVec x, polyVec y] := by
    rw [hUeq, hVeq]
    exact hlin
  refine ⟨{
    c := c
    x := x
    y := y
    c_pos := hcpos
    c_lt_scale := hclt
    c_lt_one := hcone
    independent := hlinxy
    delta_zero := ?_ }⟩
  intro j
  apply delta_normalized_zero_of_delta_zero x y
  simpa only [hUeq, hVeq] using hDelta j

/-- The scale used to choose the failing sequence. -/
def failureScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

@[simp] theorem failureScale_pos (n : ℕ) : 0 < failureScale n := by
  unfold failureScale
  positivity

theorem failureScale_tendsto_zero :
    Tendsto failureScale atTop (𝓝 0) := by
  unfold failureScale
  exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- Chosen normalized failure at scale `1/(n+1)`. -/
noncomputable def failureDatumSeq
    (d : ℕ) (hd : 4 ≤ d) (hfail : EscapeFailureHypothesis d)
    (n : ℕ) : NormalizedFailureDatum d (failureScale n) :=
  Classical.choice
    (nonempty_normalizedFailureDatum d hd (failureScale n)
      (failureScale_pos n) hfail)

/-- The chosen rotations tend to zero. -/
theorem failureDatumSeq_c_tendsto_zero
    (d : ℕ) (hd : 4 ≤ d) (hfail : EscapeFailureHypothesis d) :
    Tendsto (fun n => (failureDatumSeq d hd hfail n).c) atTop (𝓝 0) := by
  exact squeeze_zero
    (fun n => (failureDatumSeq d hd hfail n).c_pos.le)
    (fun n => (failureDatumSeq d hd hfail n).c_lt_scale.le)
    failureScale_tendsto_zero

/-- The normalized pair attached to the chosen failure datum. -/
def failurePairPoint
    (d : ℕ) (hd : 4 ≤ d) (hfail : EscapeFailureHypothesis d)
    (n : ℕ) : CoeffPair d :=
  let w := failureDatumSeq d hd hfail n
  normalizedPairPoint w.x w.y

/-- Every point of the chosen sequence lies in the Stiefel set. -/
theorem failurePairPoint_mem
    (d : ℕ) (hd : 4 ≤ d) (hfail : EscapeFailureHypothesis d)
    (n : ℕ) :
    failurePairPoint d hd hfail n ∈ orthonormalPairSet d := by
  exact normalizedPairPoint_mem
    (failureDatumSeq d hd hfail n).x
    (failureDatumSeq d hd hfail n).y
    (failureDatumSeq d hd hfail n).independent

/-- Compactness supplies a convergent subsequence of normalized failing
planes, with an orthonormal limit. -/
theorem failurePair_tendsto_subseq
    (d : ℕ) (hd : 4 ≤ d) (hfail : EscapeFailureHypothesis d) :
    ∃ p ∈ orthonormalPairSet d, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      Tendsto (failurePairPoint d hd hfail ∘ φ) atTop (𝓝 p) := by
  exact (orthonormalPairSet_isCompact d).tendsto_subseq
    (failurePairPoint_mem d hd hfail)

end

end PhaseRetrieval