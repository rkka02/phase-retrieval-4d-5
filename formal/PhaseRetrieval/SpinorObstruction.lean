/-
Section 7, algebraic K-theory endpoint.

This file isolates the final lattice contradiction in the spinor argument.
The coefficient-vector model below is the canonical underlying abelian group
of `ℤ[μ]/(μ^(n+1))`; rationalization is coefficientwise.  Consequently the
statement `thetaTruncation_not_integral` is exactly the last step of paper
Theorem 7.3 once the geometric construction has identified the half-spinor
class with `Θ_d`.

No custom axioms are used here.
-/
import PhaseRetrieval.SpinorArithmetic

namespace PhaseRetrieval

/-- Coefficient-vector model of the additive group of
`ℤ[μ]/(μ^(n+1))`.  Entry `j` is the coefficient of `μ^j`. -/
abbrev IntegralTruncation (n : ℕ) := Fin (n + 1) → ℤ

/-- Coefficient-vector model of the additive group of
`ℚ[μ]/(μ^(n+1))`. -/
abbrev RationalTruncation (n : ℕ) := Fin (n + 1) → ℚ

/-- Coefficientwise rationalization of a truncated integral class. -/
def rationalizeTruncation {n : ℕ} (x : IntegralTruncation n) :
    RationalTruncation n :=
  fun j ↦ (x j : ℚ)

/-- The coefficient vector of the paper's class `Θ_d`, truncated modulo
`μ^(d-1)`. -/
noncomputable def thetaTruncation (d : ℕ) : RationalTruncation (d - 2) :=
  fun j ↦ thetaCoeff d j

/-- A rational truncated class has integral coordinates precisely when it is
in the coefficientwise rationalization image. -/
def HasIntegralCoordinates {n : ℕ} (x : RationalTruncation n) : Prop :=
  ∃ z : IntegralTruncation n, rationalizeTruncation z = x

/-- Coefficientwise form of integrality.  This lemma is deliberately stated
both ways so later topological code can use whichever interface is more
convenient. -/
theorem hasIntegralCoordinates_iff {n : ℕ} (x : RationalTruncation n) :
    HasIntegralCoordinates x ↔ ∀ j, IsIntegralRat (x j) := by
  constructor
  · rintro ⟨z, rfl⟩ j
    exact ⟨z j, rfl⟩
  · intro h
    choose z hz using h
    refine ⟨fun j ↦ z j, ?_⟩
    funext j
    change (z j : ℚ) = x j
    exact (hz j).symm

/-- The exact lattice contradiction at the end of Theorem 7.3: when
`d = 2^s + 2`, the rational class `Θ_d mod μ^(d-1)` is not the
rationalization of any integral truncated class. -/
theorem thetaTruncation_not_integral (s : ℕ) (hs : 1 ≤ s) :
    ¬ HasIntegralCoordinates (thetaTruncation (2 ^ s + 2)) := by
  intro h
  have hall := (hasIntegralCoordinates_iff
    (thetaTruncation (2 ^ s + 2))).1 h
  have htop : IsIntegralRat
      (thetaCoeff (2 ^ s + 2) (2 ^ s)) := by
    have hj : (2 ^ s : ℕ) < (2 ^ s + 2) - 1 := by omega
    exact hall ⟨2 ^ s, by simpa using hj⟩
  exact thetaTop_not_integral s hs htop

/-- Bundle-class-facing endpoint.  Any honest class with integral
coordinates that is identified with `Θ_(2^s+2)` produces a contradiction.
The forthcoming geometric/K-theory layer only has to construct `spinorClass`
and prove `hclass`; the arithmetic obstruction is completely discharged
here. -/
theorem spinorClass_identification_impossible (s : ℕ) (hs : 1 ≤ s)
    (spinorClass : IntegralTruncation (2 ^ s))
    (hclass : rationalizeTruncation spinorClass =
      thetaTruncation (2 ^ s + 2)) : False := by
  exact thetaTruncation_not_integral s hs ⟨spinorClass, hclass⟩

end PhaseRetrieval
