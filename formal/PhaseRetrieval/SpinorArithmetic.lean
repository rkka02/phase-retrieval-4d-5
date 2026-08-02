/-
T9, Layer 0: the spinor class coefficient arithmetic — no axioms.
Registry T9; paper §"spinor obstruction"; source 007/01.

This layer proves, for ALL s ≥ 1 (not finitely many instances as in the
Python verifiers), that the top coefficient of
  Θ_d(μ) = 2^(d−4) (1+μ)^(d/2) (1+μ/2)^(−d),   d = 2^s + 2,
is a half-integer.  SCOPE (008/review4 M1): the geometric and K-theoretic
construction that produces the integrality constraint (paper §7.1–7.3:
intensity embedding, normal bundles, Gysin, spin structures, spinor
classes) is NOT formalized in this package — neither as theorems nor as
axioms.  This file is the arithmetic core only; the paper must not claim
more (candidate axioms for a future layer are listed in AXIOMS.md as
roadmap, not as current content).
-/
import PhaseRetrieval.Parity

namespace PhaseRetrieval

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Coefficient of `μ^k` in `Θ_d(μ) = 2^(d−4)(1+μ)^(d/2)(1+μ/2)^(−d)`,
as an exact rational:
`c_k = Σ_a C(d/2, a) · (−1)^(k−a) · C(d−1+k−a, k−a) · 2^(d−4+a−k)`. -/
noncomputable def thetaCoeff (d k : ℕ) : ℚ :=
  ∑ a ∈ Finset.range (min k (d / 2) + 1),
    (Nat.choose (d / 2) a : ℚ) * (-1) ^ (k - a) *
    (Nat.choose (d - 1 + (k - a)) (k - a) : ℚ) *
    (2 : ℚ) ^ (d - 4 + a) / (2 : ℚ) ^ k

/-- A rational number is integral when it is the image of an integer. -/
def IsIntegralRat (x : ℚ) : Prop :=
  ∃ z : ℤ, x = z

/-- A rational number is half-integral with nonzero fractional part when it
belongs to `ℤ + 1/2`. -/
def IsHalfIntegralRat (x : ℚ) : Prop :=
  ∃ z : ℤ, x = z + 1 / 2

/-- Pin the definition: `Θ_4 = 1 − μ²/2` (Huang's case), i.e.
`c_0 = 1, c_1 = 0, c_2 = −1/2` at `d = 4`. -/
theorem thetaCoeff_d4 :
    thetaCoeff 4 0 = 1 ∧ thetaCoeff 4 1 = 0 ∧ thetaCoeff 4 2 = -(1/2) := by
  norm_num [thetaCoeff, Finset.sum_range_succ, Nat.choose]

private theorem rat_two_pow_add_div (n r : ℕ) :
    (2 : ℚ) ^ (n + r) / (2 : ℚ) ^ n = (2 : ℚ) ^ r := by
  rw [pow_add]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))

private theorem rat_two_pow_div_pow_add (n r : ℕ) :
    (2 : ℚ) ^ n / (2 : ℚ) ^ (n + r) = 1 / (2 : ℚ) ^ r := by
  rw [pow_add]
  field_simp

private theorem negOne_pow_even_sub {n a : ℕ} (hn : Even n) (ha : a ≤ n) :
    (-1 : ℚ) ^ (n - a) = (-1 : ℚ) ^ a := by
  calc
    (-1 : ℚ) ^ (n - a) = (-1) ^ (n - a) * 1 := by simp
    _ = (-1) ^ (n - a) * ((-1) ^ a * (-1) ^ a) := by
      rw [← pow_add, (Even.add_self a).neg_one_pow]
    _ = ((-1) ^ (n - a) * (-1) ^ a) * (-1) ^ a := by ring
    _ = (-1) ^ n * (-1) ^ a := by rw [← pow_add, Nat.sub_add_cancel ha]
    _ = (-1) ^ a := by rw [hn.neg_one_pow, one_mul]

/-- All coefficients whose displayed power of two has nonnegative exponent
are integral.  This is the `j ≤ d-4` part of Proposition `prop:integrality`. -/
theorem thetaCoeff_integral_of_le_sub_four (d j : ℕ) (hd : 4 ≤ d)
    (hj : j ≤ d - 4) : IsIntegralRat (thetaCoeff d j) := by
  let z : ℤ := ∑ a ∈ Finset.range (min j (d / 2) + 1),
    (Nat.choose (d / 2) a : ℤ) * (-1 : ℤ) ^ (j - a) *
      Nat.choose (d - 1 + (j - a)) (j - a) * (2 : ℤ) ^ (d - 4 - j + a)
  refine ⟨z, ?_⟩
  rw [thetaCoeff]
  simp only [z]
  push_cast
  apply Finset.sum_congr rfl
  intro a ha
  have hexp : d - 4 + a = j + (d - 4 - j + a) := by omega
  rw [hexp, mul_div_assoc, rat_two_pow_add_div]

/-- The two possibly-non-integral terms of the top coefficient sum to
`(A − d·B)/4` with `A = C(2n+1, n)`, `B = C(2n, n−1)`, `n = d−2`.
(007/01 §9, hand-verified.) -/
theorem thetaTop_split (d : ℕ) (hd : 4 ≤ d) (hev : Even d) :
    ∃ z : ℤ, thetaCoeff d (d - 2) =
      ((Nat.choose (2 * (d - 2) + 1) (d - 2) : ℚ) -
        d * Nat.choose (2 * (d - 2)) (d - 3)) / 4 + z := by
  rcases hev with ⟨q, rfl⟩
  have hq : 2 ≤ q := by omega
  let z : ℤ := ∑ i ∈ Finset.range (q - 1),
    (Nat.choose q (2 + i) : ℤ) * (-1 : ℤ) ^ (2 + i) *
      Nat.choose ((q + q) - 1 + ((q + q) - 2 - (2 + i)))
        ((q + q) - 2 - (2 + i)) * (2 : ℤ) ^ i
  refine ⟨z, ?_⟩
  rw [thetaCoeff, show min (q + q - 2) ((q + q) / 2) = q by omega]
  rw [show q + 1 = 2 + (q - 1) by omega, Finset.sum_range_add]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hhalf : (q + q) / 2 = q := by omega
  have heven : Even (q + q - 2) := ⟨q - 1, by omega⟩
  have hsign0 : (-1 : ℚ) ^ (q + q - 2) = 1 := heven.neg_one_pow
  have hsign1 : (-1 : ℚ) ^ (q + q - 2 - 1) = -1 := by
    rw [negOne_pow_even_sub heven (by omega)]
    norm_num
  have hpow0 :
      (2 : ℚ) ^ (q + q - 4) / (2 : ℚ) ^ (q + q - 2) = 1 / 4 := by
    rw [show q + q - 2 = (q + q - 4) + 2 by omega]
    convert rat_two_pow_div_pow_add (q + q - 4) 2 using 1 <;> norm_num
  have hpow1 :
      (2 : ℚ) ^ (q + q - 4 + 1) / (2 : ℚ) ^ (q + q - 2) = 1 / 2 := by
    rw [show q + q - 2 = (q + q - 4 + 1) + 1 by omega]
    convert rat_two_pow_div_pow_add (q + q - 4 + 1) 1 using 1 <;> norm_num
  have htop0 :
      q + q - 1 + (q + q - 2) = 2 * (q + q - 2) + 1 := by omega
  have htop1 :
      q + q - 1 + (q + q - 2 - 1) = 2 * (q + q - 2) := by omega
  have hbot1 : q + q - 2 - 1 = q + q - 3 := by omega
  have htail :
      (∑ x ∈ Finset.range (q - 1),
        (Nat.choose ((q + q) / 2) (2 + x) : ℚ) *
            (-1) ^ (q + q - 2 - (2 + x)) *
              Nat.choose (q + q - 1 + (q + q - 2 - (2 + x)))
                (q + q - 2 - (2 + x)) *
            (2 : ℚ) ^ (q + q - 4 + (2 + x)) /
          (2 : ℚ) ^ (q + q - 2)) = (z : ℚ) := by
    simp only [z]
    push_cast
    apply Finset.sum_congr rfl
    intro x hx
    have hxlt : x < q - 1 := Finset.mem_range.mp hx
    have hle : 2 + x ≤ q + q - 2 := by omega
    have hsign :
        (-1 : ℚ) ^ (q + q - 2 - (2 + x)) = (-1 : ℚ) ^ (2 + x) :=
      negOne_pow_even_sub heven hle
    have hpow :
        (2 : ℚ) ^ (q + q - 4 + (2 + x)) / (2 : ℚ) ^ (q + q - 2) =
          (2 : ℚ) ^ x := by
      have hqpred : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
      rw [show q + q - 4 + (2 + x) = (q + q - 2) + x by omega]
      exact rat_two_pow_add_div (q + q - 2) x
    rw [hhalf, hsign, mul_div_assoc, hpow]
  rw [htail]
  simp only [Nat.sub_zero, Nat.add_zero]
  rw [hhalf, hsign0, hsign1, htop0, htop1, hbot1]
  rw [mul_div_assoc, hpow0, mul_div_assoc, hpow1]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul]
  push_cast
  ring

/-- The numerator in `thetaTop_split` collapses to a single central
binomial coefficient.  With `n = d-2`, this is the identity
`A - dB = -(n-1) C(2n,n)` used in Proposition `prop:integrality`. -/
theorem thetaTop_binomial_collapse (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.choose (2 * n + 1) n : ℚ) -
      (n + 2) * Nat.choose (2 * n) (n - 1)) =
      -((n - 1 : ℕ) : ℚ) * Nat.choose (2 * n) n := by
  have hpascal : Nat.choose (2 * n + 1) n =
      Nat.choose (2 * n) (n - 1) + Nat.choose (2 * n) n := by
    have hpred : (n - 1).succ = n := by omega
    have h := Nat.choose_succ_succ (2 * n) (n - 1)
    rw [hpred] at h
    simpa [Nat.succ_eq_add_one] using h
  have hadjacent : Nat.choose (2 * n) n * n =
      Nat.choose (2 * n) (n - 1) * (n + 1) := by
    have hpred : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hdiff : 2 * n - (n - 1) = n + 1 := by omega
    simpa [hpred, hdiff] using Nat.choose_succ_right_eq (2 * n) (n - 1)
  have hpascalQ : (Nat.choose (2 * n + 1) n : ℚ) =
      Nat.choose (2 * n) (n - 1) + Nat.choose (2 * n) n := by
    exact_mod_cast hpascal
  have hadjacentQ : (Nat.choose (2 * n) n : ℚ) * n =
      Nat.choose (2 * n) (n - 1) * (n + 1) := by
    exact_mod_cast hadjacent
  rw [hpascalQ]
  push_cast [Nat.cast_sub hn]
  nlinarith

/-- The top coefficient modulo integers is exactly
`-(d-3) C(2(d-2),d-2) / 4`. -/
theorem thetaTop_collapse (d : ℕ) (hd : 4 ≤ d) (hev : Even d) :
    ∃ z : ℤ, thetaCoeff d (d - 2) =
      -((d - 3 : ℕ) : ℚ) * Nat.choose (2 * (d - 2)) (d - 2) / 4 + z := by
  obtain ⟨z, hz⟩ := thetaTop_split d hd hev
  refine ⟨z, ?_⟩
  rw [hz]
  have hcollapse := thetaTop_binomial_collapse (d - 2) (by omega)
  have hdform : d = (d - 2) + 2 := by omega
  have hpred : d - 2 - 1 = d - 3 := by omega
  have hdformQ : (d : ℚ) = ((d - 2 : ℕ) : ℚ) + 2 := by
    exact_mod_cast hdform
  rw [← hpred, hdformQ, hcollapse]

private theorem four_dvd_choose_adjacent_of_even (n : ℕ) (hn : 1 ≤ n)
    (hev : Even n) : 4 ∣ Nat.choose (2 * n) (n - 1) := by
  have htwoC : 2 ∣ Nat.choose (2 * n) n := by
    simpa only [Nat.centralBinom_eq_two_mul_choose] using
      Nat.two_dvd_centralBinom_of_one_le hn
  have htwoN : 2 ∣ n := even_iff_two_dvd.mp hev
  have hrel :
      Nat.choose (2 * n) n * n = Nat.choose (2 * n) (n - 1) * (n + 1) := by
    have hpred : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hdiff : 2 * n - (n - 1) = n + 1 := by omega
    simpa [hpred, hdiff] using Nat.choose_succ_right_eq (2 * n) (n - 1)
  have hcoprimeTwo : Nat.Coprime 2 (n + 1) := by
    simpa using hev.add_one
  have hcoprimeFour : Nat.Coprime 4 (n + 1) := by
    simpa using Nat.Coprime.pow_left 2 hcoprimeTwo
  have hfourProduct : 4 ∣ Nat.choose (2 * n) n * n := by
    obtain ⟨u, hu⟩ := htwoC
    obtain ⟨v, hv⟩ := htwoN
    refine ⟨u * v, ?_⟩
    rw [hu, hv]
    ring
  exact hcoprimeFour.dvd_of_dvd_mul_right (hrel ▸ hfourProduct)

/-- The penultimate coefficient `c_(d-3)` is integral for every even
`d ≥ 4`.  Its only apparent denominator is killed by the adjacent central
binomial coefficient. -/
theorem thetaCoeff_penultimate_integral (d : ℕ) (hd : 4 ≤ d) (hev : Even d) :
    IsIntegralRat (thetaCoeff d (d - 3)) := by
  have hnEven : Even (d - 2) := by
    obtain ⟨q, hq⟩ := hev
    exact ⟨q - 1, by omega⟩
  have hfourB := four_dvd_choose_adjacent_of_even (d - 2) (by omega) hnEven
  have htwoB : 2 ∣ Nat.choose (2 * (d - 2)) (d - 3) :=
    dvd_trans (by norm_num) hfourB
  obtain ⟨b, hb⟩ := htwoB
  let r := min (d - 3) (d / 2)
  have hr : 1 ≤ r := by simp [r]; omega
  let tail : ℤ := ∑ x ∈ Finset.range r,
    (Nat.choose (d / 2) (1 + x) : ℤ) * (-1 : ℤ) ^ (d - 3 - (1 + x)) *
      Nat.choose (d - 1 + (d - 3 - (1 + x))) (d - 3 - (1 + x)) *
        (2 : ℤ) ^ x
  refine ⟨-(b : ℤ) + tail, ?_⟩
  rw [thetaCoeff]
  change (∑ a ∈ Finset.range (r + 1), _) = _
  rw [show r + 1 = 1 + r by omega, Finset.sum_range_add]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.sub_zero, Nat.add_zero, Nat.cast_one, one_mul]
  have hsign : (-1 : ℚ) ^ (d - 3) = -1 := by
    apply Odd.neg_one_pow
    obtain ⟨q, hq⟩ := hev
    exact ⟨q - 2, by omega⟩
  have htop : d - 1 + (d - 3) = 2 * (d - 2) := by omega
  have hpow :
      (2 : ℚ) ^ (d - 4) / (2 : ℚ) ^ (d - 3) = 1 / 2 := by
    rw [show d - 3 = (d - 4) + 1 by omega]
    convert rat_two_pow_div_pow_add (d - 4) 1 using 1 <;> norm_num
  have htail :
      (∑ x ∈ Finset.range r,
        (Nat.choose (d / 2) (1 + x) : ℚ) * (-1) ^ (d - 3 - (1 + x)) *
          Nat.choose (d - 1 + (d - 3 - (1 + x))) (d - 3 - (1 + x)) *
            (2 : ℚ) ^ (d - 4 + (1 + x)) / (2 : ℚ) ^ (d - 3)) =
        (tail : ℚ) := by
    simp only [tail]
    push_cast
    apply Finset.sum_congr rfl
    intro x hx
    have hexp : d - 4 + (1 + x) = (d - 3) + x := by omega
    rw [hexp, mul_div_assoc, rat_two_pow_add_div]
  rw [htail, hsign, htop, mul_div_assoc, hpow, hb]
  push_cast
  ring

/-- Every coefficient strictly below the top cell is integral for even
`d ≥ 4`. -/
theorem thetaCoeff_integral_below_top (d j : ℕ) (hd : 4 ≤ d) (hev : Even d)
    (hj : j < d - 2) : IsIntegralRat (thetaCoeff d j) := by
  by_cases hlow : j ≤ d - 4
  · exact thetaCoeff_integral_of_le_sub_four d j hd hlow
  · have hjpen : j = d - 3 := by omega
    simpa [hjpen] using thetaCoeff_penultimate_integral d hd hev

/-- Kummer's theorem in the exact form used by T9: the central binomial
coefficient at a power of two contains exactly one factor of two. -/
private theorem centralChoose_pow_two_exact (s : ℕ) :
    2 ∣ Nat.choose (2 * 2 ^ s) (2 ^ s) ∧
      ¬ 4 ∣ Nat.choose (2 * 2 ^ s) (2 ^ s) := by
  have hval₀ := Nat.prime_two.emultiplicity_choose_prime_pow
    (n := s + 1) (k := 2 ^ s) (by rw [pow_succ]; omega) (by positivity)
  have hval :
      emultiplicity 2 (Nat.choose (2 * 2 ^ s) (2 ^ s)) = (1 : ℕ∞) := by
    simpa [pow_succ, mul_comm,
      _root_.multiplicity_pow_self Nat.prime_two.ne_zero
        Nat.prime_two.prime.not_unit] using hval₀
  constructor
  · have hp : (2 : ℕ) ^ 1 ∣ Nat.choose (2 * 2 ^ s) (2 ^ s) :=
      pow_dvd_iff_le_emultiplicity.mpr (by simp [hval])
    simpa using hp
  · intro hfour
    have hp : (2 : ℕ) ^ 2 ∣ Nat.choose (2 * 2 ^ s) (2 ^ s) := by
      simpa using hfour
    have hle := pow_dvd_iff_le_emultiplicity.mp hp
    rw [hval] at hle
    norm_num at hle

/-- A central binomial coefficient is twice an odd factor times the preceding
Catalan number.  This turns its divisibility by four into Catalan parity. -/
private theorem centralChoose_eq_two_mul_odd_mul_catalan (n : ℕ) (hn : 1 ≤ n) :
    Nat.choose (2 * n) n = 2 * ((2 * n - 1) * catalan (n - 1)) := by
  have hcat : n * catalan (n - 1) = Nat.choose (2 * n - 2) (n - 1) := by
    have h := succ_mul_catalan_eq_centralBinom (n - 1)
    rw [show n - 1 + 1 = n by omega, Nat.centralBinom_eq_two_mul_choose] at h
    simpa [show 2 * (n - 1) = 2 * n - 2 by omega] using h
  have hrel : Nat.choose (2 * n - 2) (n - 1) * (2 * n - 1) =
      Nat.choose (2 * n - 1) (n - 1) * n := by
    have h := Nat.choose_mul_succ_eq (2 * n - 2) (n - 1)
    have htop : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    have hdiff : 2 * n - 1 - (n - 1) = n := by omega
    rw [htop, hdiff] at h
    exact h
  have hB : Nat.choose (2 * n - 1) (n - 1) =
      (2 * n - 1) * catalan (n - 1) := by
    have hmul : n * Nat.choose (2 * n - 1) (n - 1) =
        n * ((2 * n - 1) * catalan (n - 1)) := by
      calc
        n * Nat.choose (2 * n - 1) (n - 1) =
            Nat.choose (2 * n - 1) (n - 1) * n := by ring
        _ = Nat.choose (2 * n - 2) (n - 1) * (2 * n - 1) := hrel.symm
        _ = (n * catalan (n - 1)) * (2 * n - 1) := by rw [hcat]
        _ = n * ((2 * n - 1) * catalan (n - 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hn hmul
  have hpascal : Nat.choose (2 * n) n =
      Nat.choose (2 * n - 1) (n - 1) + Nat.choose (2 * n - 1) n := by
    have hpred : (n - 1).succ = n := by omega
    have h := Nat.choose_succ_succ (2 * n - 1) (n - 1)
    rw [hpred] at h
    have htop : (2 * n - 1).succ = 2 * n := by omega
    rw [htop] at h
    exact h
  have hsymm : Nat.choose (2 * n - 1) n =
      Nat.choose (2 * n - 1) (n - 1) := by
    have h := Nat.choose_symm (show n ≤ 2 * n - 1 by omega)
    rw [show 2 * n - 1 - n = n - 1 by omega] at h
    exact h.symm
  rw [hpascal, hsymm, hB]
  ring

private theorem catalan_ne_zero_spinor (n : ℕ) : catalan n ≠ 0 := by
  intro hz
  have h := succ_mul_catalan_eq_centralBinom n
  rw [hz, mul_zero] at h
  exact (Nat.centralBinom_ne_zero n) h.symm

/-- For positive `n`, having at least two `1` bits is exactly the failure to
be a power of two.  This is the binary-digit-sum form of the parity criterion
in Proposition `prop:integrality`. -/
theorem binaryDigitSum_two_le_iff_not_pow_two (n : ℕ) (hn : 1 ≤ n) :
    2 ≤ binaryDigitSum n ↔ ¬ ∃ s : ℕ, n = 2 ^ s := by
  constructor
  · intro hbits hpow
    have hodd : Odd (catalan (n - 1)) :=
      (catalan_odd_iff_pow2 n hn).2 hpow
    have hnotdvd : ¬ 2 ∣ catalan (n - 1) := by
      rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
      exact hodd
    have hval0 : padicValNat 2 (catalan (n - 1)) = 0 :=
      padicValNat.eq_zero_of_not_dvd hnotdvd
    have hval := catalan_two_adic_valuation n hn
    omega
  · intro hnotpow
    have hnotodd : ¬ Odd (catalan (n - 1)) := by
      intro hodd
      exact hnotpow ((catalan_odd_iff_pow2 n hn).1 hodd)
    have heven : Even (catalan (n - 1)) := Nat.not_odd_iff_even.mp hnotodd
    have hdiv : 2 ∣ catalan (n - 1) := even_iff_two_dvd.mp heven
    have hvalge : 1 ≤ padicValNat 2 (catalan (n - 1)) :=
      one_le_padicValNat_of_dvd (catalan_ne_zero_spinor (n - 1)) hdiv
    have hval := catalan_two_adic_valuation n hn
    omega

/-- For positive `n`, the central binomial coefficient is divisible by four
exactly when `n` is not a power of two. -/
theorem four_dvd_centralChoose_iff_not_pow_two (n : ℕ) (hn : 1 ≤ n) :
    4 ∣ Nat.choose (2 * n) n ↔ ¬ ∃ s : ℕ, n = 2 ^ s := by
  constructor
  · intro hfour hpow
    rcases hpow with ⟨s, hs⟩
    subst n
    exact (centralChoose_pow_two_exact s).2 hfour
  · intro hnotpow
    have hcatNotOdd : ¬ Odd (catalan (n - 1)) := by
      intro hodd
      exact hnotpow ((catalan_odd_iff_pow2 n hn).1 hodd)
    obtain hcatEven | hcatOdd := Nat.even_or_odd (catalan (n - 1))
    · obtain ⟨u, hu⟩ := hcatEven
      rw [centralChoose_eq_two_mul_odd_mul_catalan n hn, hu]
      refine ⟨(2 * n - 1) * u, ?_⟩
      ring
    · exact (hcatNotOdd hcatOdd).elim

/-- If `d-2` is not a power of two, the collapsed top coefficient is an
integer. -/
theorem thetaTop_integral_of_not_pow_two (d : ℕ) (hd : 4 ≤ d) (hev : Even d)
    (hnotpow : ¬ ∃ s : ℕ, d - 2 = 2 ^ s) :
    IsIntegralRat (thetaCoeff d (d - 2)) := by
  have hfour : 4 ∣ Nat.choose (2 * (d - 2)) (d - 2) :=
    (four_dvd_centralChoose_iff_not_pow_two (d - 2) (by omega)).2 hnotpow
  obtain ⟨u, hu⟩ := hfour
  obtain ⟨z, hz⟩ := thetaTop_collapse d hd hev
  refine ⟨z - ((d - 3) * u : ℕ), ?_⟩
  rw [hz, hu]
  push_cast
  ring

/-- If `d-2` is a power of two, the top coefficient lies in `ℤ + 1/2`.
The parity input is the exact single factor of two in the central binomial
coefficient. -/
theorem thetaTop_half_integral_of_pow_two (d s : ℕ) (hd : 4 ≤ d)
    (hev : Even d) (hpow : d - 2 = 2 ^ s) :
    IsHalfIntegralRat (thetaCoeff d (d - 2)) := by
  obtain ⟨z, hz⟩ := thetaTop_collapse d hd hev
  have htwoC : 2 ∣ Nat.choose (2 * (d - 2)) (d - 2) := by
    simpa [hpow] using (centralChoose_pow_two_exact s).1
  have hnotFourC : ¬ 4 ∣ Nat.choose (2 * (d - 2)) (d - 2) := by
    simpa [hpow] using (centralChoose_pow_two_exact s).2
  obtain ⟨u, hu⟩ := htwoC
  have huOdd : Odd u := by
    obtain huEven | huOdd := Nat.even_or_odd u
    · obtain ⟨v, hv⟩ := huEven
      exfalso
      apply hnotFourC
      refine ⟨v, ?_⟩
      rw [hu, hv]
      ring
    · exact huOdd
  have hdm3Odd : Odd (d - 3) := by
    obtain ⟨q, hq⟩ := hev
    exact ⟨q - 2, by omega⟩
  obtain ⟨t, ht⟩ := hdm3Odd.mul huOdd
  have htQ : (((d - 3) * u : ℕ) : ℚ) = 2 * (t : ℚ) + 1 := by
    exact_mod_cast ht
  have hterm :
      -((d - 3 : ℕ) : ℚ) * ((2 * u : ℕ) : ℚ) / 4 =
        -(2 * (t : ℚ) + 1) / 2 := by
    push_cast
    rw [← htQ]
    push_cast
    ring
  refine ⟨z - (t : ℤ) - 1, ?_⟩
  rw [hz, hu, hterm]
  push_cast
  ring

private theorem integralRat_disjoint_halfIntegralRat (x : ℚ) :
    IsIntegralRat x → ¬ IsHalfIntegralRat x := by
  rintro ⟨z, hz⟩ ⟨w, hw⟩
  have hcast : (((2 * z : ℤ) : ℤ) : ℚ) = ((2 * w + 1 : ℤ) : ℚ) := by
    push_cast
    rw [← hz, hw]
    ring
  have hint : 2 * z = 2 * w + 1 := by
    exact_mod_cast hcast
  omega

/-- Exact top-coefficient criterion from Proposition `prop:integrality`:
for even `d ≥ 4`, the top coefficient is integral iff `d-2` is not a
power of two. -/
theorem thetaTop_integral_iff_not_pow_two (d : ℕ) (hd : 4 ≤ d) (hev : Even d) :
    IsIntegralRat (thetaCoeff d (d - 2)) ↔
      ¬ ∃ s : ℕ, d - 2 = 2 ^ s := by
  constructor
  · intro hint hpow
    rcases hpow with ⟨s, hs⟩
    exact integralRat_disjoint_halfIntegralRat _ hint
      (thetaTop_half_integral_of_pow_two d s hd hev hs)
  · exact thetaTop_integral_of_not_pow_two d hd hev

/-- Binary-digit-sum form of the exact top-coefficient criterion: the top
coefficient is integral exactly when `d-2` has at least two `1` bits. -/
theorem thetaTop_integral_iff_binaryDigitSum_two_le (d : ℕ) (hd : 4 ≤ d)
    (hev : Even d) :
    IsIntegralRat (thetaCoeff d (d - 2)) ↔ 2 ≤ binaryDigitSum (d - 2) := by
  exact (thetaTop_integral_iff_not_pow_two d hd hev).trans
    (binaryDigitSum_two_le_iff_not_pow_two (d - 2) (by omega)).symm

/-- All coefficients in the truncation `j < d-1` are integral exactly when
`d-2` is not a power of two. -/
theorem thetaCoeff_truncated_integral_iff_not_pow_two (d : ℕ) (hd : 4 ≤ d)
    (hev : Even d) :
    (∀ j, j < d - 1 → IsIntegralRat (thetaCoeff d j)) ↔
      ¬ ∃ s : ℕ, d - 2 = 2 ^ s := by
  constructor
  · intro hall
    apply (thetaTop_integral_iff_not_pow_two d hd hev).1
    exact hall (d - 2) (by omega)
  · intro hnotpow j hj
    by_cases hbelow : j < d - 2
    · exact thetaCoeff_integral_below_top d j hd hev hbelow
    · have hjtop : j = d - 2 := by omega
      subst j
      exact (thetaTop_integral_iff_not_pow_two d hd hev).2 hnotpow

/-- Binary-digit-sum form of the full truncation criterion. -/
theorem thetaCoeff_truncated_integral_iff_binaryDigitSum_two_le (d : ℕ)
    (hd : 4 ≤ d) (hev : Even d) :
    (∀ j, j < d - 1 → IsIntegralRat (thetaCoeff d j)) ↔
      2 ≤ binaryDigitSum (d - 2) := by
  exact (thetaCoeff_truncated_integral_iff_not_pow_two d hd hev).trans
    (binaryDigitSum_two_le_iff_not_pow_two (d - 2) (by omega)).symm

/-- **T9 arithmetic core, all `s` at once**: for `d = 2^s + 2`, `s ≥ 1`,
the top coefficient of `Θ_d` has 2-adic denominator exactly 2 — in
particular it is not an integer. (Kummer: `ν₂(A) = 1 < ν₂(d·B)`.) -/
theorem thetaTop_not_integral (s : ℕ) (hs : 1 ≤ s) :
    ¬ ∃ z : ℤ, thetaCoeff (2 ^ s + 2) (2 ^ s) = z := by
  intro hint
  have htwoN : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
  have hd : 4 ≤ 2 ^ s + 2 := by
    have : 2 ≤ 2 ^ s := Nat.le_of_dvd (by positivity) htwoN
    omega
  have hev : Even (2 ^ s + 2) :=
    (even_iff_two_dvd.mpr htwoN).add (by norm_num)
  have htopIntegral :
      IsIntegralRat (thetaCoeff (2 ^ s + 2) ((2 ^ s + 2) - 2)) := by
    simpa [IsIntegralRat] using hint
  have hnotpow :=
    (thetaTop_integral_iff_not_pow_two (2 ^ s + 2) hd hev).1 htopIntegral
  exact hnotpow ⟨s, by omega⟩

end PhaseRetrieval
