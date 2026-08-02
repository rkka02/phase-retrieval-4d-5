/-
Definitions for the 4d−5 phase retrieval classification.
Source of truth: blueprint/src/content.tex chapter 1; CONVENTION.md v2.6 §1.2.
Handoff contract: LEAN_HANDOFF.md (statement fidelity rule S).
-/
import Mathlib

open Polynomial Complex

namespace PhaseRetrieval

/-- Measurement magnitude of one linear measurement: `|⟨a, x⟩|` with the
sesquilinear pairing written out explicitly (no inner-product-space
machinery needed).  The paper's intensity is the square `|⟨a, x⟩|²`;
equality of magnitudes and equality of intensities are equivalent
hypotheses (both nonnegative), so `IsPhaseRetrievable` below is the
paper's notion verbatim (008/review4 §5.3-1). -/
noncomputable def meas {d : ℕ} (a x : Fin d → ℂ) : ℝ :=
  ‖∑ i, star (a i) * x i‖

/-- `A` does phase retrieval: equal intensities force equality up to a global phase.
(blueprint `def:pr`) -/
def IsPhaseRetrievable {d m : ℕ} (A : Fin m → Fin d → ℂ) : Prop :=
  ∀ x y : Fin d → ℂ, (∀ j, meas (A j) x = meas (A j) y) →
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ y = ω • x

/-- Blueprint-compatible spelling of `IsPhaseRetrievable`. -/
abbrev isPhaseRetrievable {d m : ℕ} (A : Fin m → Fin d → ℂ) : Prop :=
  IsPhaseRetrievable A

/-- `PR d`: some family of exactly `4d−5` vectors does phase retrieval in `ℂ^d`.
(blueprint `def:pr`) -/
def PR (d : ℕ) : Prop :=
  ∃ A : Fin (4 * d - 5) → Fin d → ℂ, IsPhaseRetrievable A

/-- The moment-curve vector `a(z) = (1, z̄, …, z̄^(d−1))`. (blueprint `def:frame`) -/
noncomputable def momentCurve (d : ℕ) (z : ℂ) : Fin d → ℂ :=
  fun k => (starRingEnd ℂ z) ^ (k : ℕ)

/-- The real-anchor/non-real-point moment-curve family from blueprint
`def:frame`.  Distinctness and non-reality are hypotheses of the theorems
that use the family, not data stored in the definition. -/
noncomputable def frame {p q : ℕ} (d : ℕ)
    (R : Fin p → ℝ) (Z : Fin q → ℂ) : Fin (p + q) → Fin d → ℂ :=
  Fin.append (fun j => momentCurve d (R j))
    (fun j => momentCurve d (Z j))

/-- The signal–polynomial dictionary: `⟨a(z), x⟩ = f_x(z)` where `f_x` has
coefficient vector `x`. (blueprint `def:dictionary`) -/
noncomputable def signalPoly {d : ℕ} (x : Fin d → ℂ) : Polynomial ℂ :=
  ∑ k, Polynomial.C (x k) * Polynomial.X ^ (k : ℕ)

/-- The mirror `f^#`: conjugate all coefficients. For real `r`,
`f^#(r) = conj (f r)`, so `|f| = |f^#|` on the real line. -/
noncomputable def mirror (f : Polynomial ℂ) : Polynomial ℂ :=
  f.map (starRingEnd ℂ)

/-- Evaluation of a real polynomial at a complex point. -/
noncomputable def evalC (z : ℂ) (U : Polynomial ℝ) : ℂ :=
  Polynomial.aeval z (U.map (algebraMap ℝ ℂ))

/-- The secant form `Δ_z(U,V) = (1/2i)(U(z)V(z̄) − U(z̄)V(z))`.
Since `U,V` have real coefficients, `U(z̄) = conj (U z)`, so the bracket is
`w − conj w = 2i·Im w`; we take the imaginary-part normal form directly.
(blueprint `def:secant`; the identity `|u(z)|² − |u#(z)|² = 4Δ_z` is
`sq_abs_sub_sq_abs_mirror` below.) -/
noncomputable def Delta (z : ℂ) (U V : Polynomial ℝ) : ℝ :=
  (evalC z U * evalC (starRingEnd ℂ z) V).im

/-- Blueprint-compatible name for the real secant form. -/
noncomputable abbrev secantForm := Delta

/-- An `n`-separator: `2n−2` non-real points, pairwise distinct and non-conjugate,
such that no real 2-plane of polynomials of degree ≤ n satisfies all the secant
equations. Stated without Grassmannians: no `ℝ`-independent pair `U,V` kills all
forms. (blueprint `def:separator`) -/
def IsSeparator (n : ℕ) (Z : Fin (2 * n - 2) → ℂ) : Prop :=
  (∀ j, (Z j).im ≠ 0) ∧
  (∀ j k, j ≠ k → Z j ≠ Z k ∧ Z j ≠ starRingEnd ℂ (Z k)) ∧
  ∀ U V : Polynomial ℝ, U.natDegree ≤ n → V.natDegree ≤ n →
    (∀ j, Delta (Z j) U V = 0) → ¬ LinearIndependent ℝ ![U, V]

/-- Complex secant form for the strong condition. -/
noncomputable def DeltaC (z : ℂ) (U V : Polynomial ℂ) : ℂ :=
  Polynomial.aeval z U * Polynomial.aeval (starRingEnd ℂ z) V -
  Polynomial.aeval (starRingEnd ℂ z) U * Polynomial.aeval z V

/-- Strong separator: additionally, for every `k < n`, every `2k−1` of the points
already have no common solution among complex 2-planes in degree ≤ k.
(blueprint `def:separator`, strong part) -/
def IsStrongSeparator (n : ℕ) (Z : Fin (2 * n - 2) → ℂ) : Prop :=
  IsSeparator n Z ∧
  ∀ k : ℕ, 1 ≤ k → k < n →
    ∀ I : Finset (Fin (2 * n - 2)), I.card = 2 * k - 1 →
      ∀ U V : Polynomial ℂ, U.natDegree ≤ k → V.natDegree ≤ k →
        (∀ j ∈ I, DeltaC (Z j) U V = 0) → ¬ LinearIndependent ℂ ![U, V]

/-! ### Basic identities (fully provable; no axioms) -/

/-- `⟨momentCurve d z, x⟩ = f_x(z)` — the dictionary identity. -/
theorem meas_momentCurve {d : ℕ} (z : ℂ) (x : Fin d → ℂ) :
    meas (momentCurve d z) x = ‖(signalPoly x).eval z‖ := by
  simp only [meas, momentCurve, signalPoly]
  rw [Polynomial.eval_finsetSum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [show star ((starRingEnd ℂ z) ^ (k : ℕ)) = z ^ (k : ℕ) by
    rw [← RCLike.star_def]
    simp]
  ring

private lemma mirror_map_real (P : Polynomial ℝ) :
    mirror (P.map (algebraMap ℝ ℂ)) = P.map (algebraMap ℝ ℂ) := by
  ext n
  simp [mirror]

private lemma evalC_conj (z : ℂ) (P : Polynomial ℝ) :
    evalC (starRingEnd ℂ z) P = starRingEnd ℂ (evalC z P) := by
  rw [show evalC (starRingEnd ℂ z) P =
      Polynomial.aeval (starRingEnd ℂ z) P by
    rw [evalC, Polynomial.aeval_def, Polynomial.aeval_def,
      Polynomial.eval₂_map]
    rfl]
  rw [show evalC z P = Polynomial.aeval z P by
    rw [evalC, Polynomial.aeval_def, Polynomial.aeval_def,
      Polynomial.eval₂_map]
    rfl]
  exact Polynomial.aeval_conj P z

private lemma mirror_add (p q : Polynomial ℂ) :
    mirror (p + q) = mirror p + mirror q := by
  simp [mirror]

private lemma mirror_mul (p q : Polynomial ℂ) :
    mirror (p * q) = mirror p * mirror q := by
  simp [mirror]

private lemma mirror_C (w : ℂ) :
    mirror (Polynomial.C w) = Polynomial.C (starRingEnd ℂ w) := by
  simp [mirror]

/-- The pivot identity `|u(z)|² − |u#(z)|² = 4 Δ_z(U,V)` for `u = U + iV`.
(blueprint `def:secant`, displayed identity; paper eq. (2.1)) -/
theorem sq_abs_sub_sq_abs_mirror (z : ℂ) (U V : Polynomial ℝ) :
    let u : Polynomial ℂ := U.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * V.map (algebraMap ℝ ℂ)
    ‖u.eval z‖^2 - ‖(mirror u).eval z‖^2
      = 4 * Delta z U V := by
  dsimp
  rw [show mirror (U.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I *
        V.map (algebraMap ℝ ℂ)) =
      U.map (algebraMap ℝ ℂ) - Polynomial.C Complex.I *
        V.map (algebraMap ℝ ℂ) by
    rw [mirror_add, mirror_mul, mirror_map_real, mirror_C, mirror_map_real]
    rw [show starRingEnd ℂ Complex.I = -Complex.I by exact Complex.conj_I]
    simp only [map_neg, sub_eq_add_neg, neg_mul]]
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C]
  change Complex.normSq (evalC z U + Complex.I * evalC z V) -
      Complex.normSq (evalC z U - Complex.I * evalC z V) =
    4 * (evalC z U * evalC (starRingEnd ℂ z) V).im
  rw [evalC_conj]
  simp [Complex.normSq_apply]
  ring

end PhaseRetrieval
