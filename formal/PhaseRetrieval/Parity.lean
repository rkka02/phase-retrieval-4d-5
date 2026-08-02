/-
Determinantal degree, Catalan factorization, 2-adic valuations.
blueprint: def:detvar, lem:nu2. Proof source: paper §6.
Fully provable (number theory; Kummer via mathlib multiplicity API).
-/
import PhaseRetrieval.Defs

namespace PhaseRetrieval

/-- Degree of the rank-≤2 determinantal variety, in closed Catalan form:
`Δ_d = C(2d−3, d−1) · catalan (d−2)`. The identification of this number
with the classical Giambelli/Thom--Porteous degree of the determinantal
variety is part of the literature package inside `ax_parity_kernel`
(Classification.lean); this closed form is project theorem material
(paper `lem:nu2`) and is the definition we compute with. -/
def detDegree (d : ℕ) : ℕ :=
  Nat.choose (2 * d - 3) (d - 1) * catalan (d - 2)

/-- Sanity values pinning the definition to the classical degrees:
`Δ_4 = 20, Δ_6 = 1764, Δ_7 = 19404, Δ_8 = 226512, Δ_9 = 2760615`. -/
theorem detDegree_values :
    detDegree 4 = 20 ∧ detDegree 6 = 1764 ∧ detDegree 7 = 19404 ∧
    detDegree 8 = 226512 ∧ detDegree 9 = 2760615 := by
  norm_num [detDegree, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

/-! ### Exact 2-adic valuations -/

/-- The sum of the binary digits of `n` (often denoted `s₂(n)`). -/
def binaryDigitSum (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem binaryDigitSum_two_mul (n : ℕ) :
    binaryDigitSum (2 * n) = binaryDigitSum n := by
  cases n with
  | zero => simp [binaryDigitSum]
  | succ n =>
      have h := Nat.digits_add 2 one_lt_two 0 (n + 1) (by omega)
        (Or.inr (by omega : n + 1 ≠ 0))
      have hs := congrArg List.sum h
      simpa [binaryDigitSum] using hs

private theorem binaryDigitSum_two_mul_add_one (n : ℕ) :
    binaryDigitSum (2 * n + 1) = binaryDigitSum n + 1 := by
  have h := Nat.digits_add 2 one_lt_two 1 n (by omega)
    (Or.inl (by omega : 1 ≠ 0))
  have hs := congrArg List.sum h
  simpa [binaryDigitSum, add_comm] using hs

private theorem padicValNat_two_mul (n : ℕ) (hn : n ≠ 0) :
    padicValNat 2 (2 * n) = padicValNat 2 n + 1 := by
  rw [padicValNat.mul (by norm_num : (2 : ℕ) ≠ 0) hn, padicValNat_self]
  omega

private theorem padicValNat_two_mul_add_one (n : ℕ) :
    padicValNat 2 (2 * n + 1) = 0 := by
  exact padicValNat.eq_zero_of_not_dvd (by omega)

/-- Incrementing a positive binary number removes its trailing ones.  In
valuation form, this says
`s₂(n-1) - ν₂(n) = s₂(n) - 1`. -/
private theorem binaryDigitSum_pred_sub_padicValNat (n : ℕ) (hn : 1 ≤ n) :
    binaryDigitSum (n - 1) - padicValNat 2 n = binaryDigitSum n - 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      obtain ⟨k, hk | hk⟩ := n.even_or_odd'
      · subst n
        have hkpos : 1 ≤ k := by omega
        have hih := ih k (by omega) hkpos
        rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega,
          binaryDigitSum_two_mul_add_one, binaryDigitSum_two_mul,
          padicValNat_two_mul k (by omega)]
        omega
      · subst n
        rw [show 2 * k + 1 - 1 = 2 * k by omega,
          binaryDigitSum_two_mul, binaryDigitSum_two_mul_add_one,
          padicValNat_two_mul_add_one]
        omega

/-- Kummer's theorem for the central binomial coefficient:
`ν₂(C(2m,m)) = s₂(m)`. -/
private theorem padicValNat_centralChoose (m : ℕ) :
    padicValNat 2 (Nat.choose (2 * m) m) = binaryDigitSum m := by
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits
    (p := 2) (k := m) (n := 2 * m) (by omega)
  norm_num at h
  change padicValNat 2 (Nat.choose (2 * m) m) =
    binaryDigitSum m + binaryDigitSum (2 * m - m) - binaryDigitSum (2 * m) at h
  rw [show 2 * m - m = m by omega, binaryDigitSum_two_mul] at h
  omega

/-- Kummer's theorem for the other binomial factor in `detDegree`:
`ν₂(C(2n-1,n)) = s₂(n)-1`. -/
private theorem padicValNat_choose_two_mul_sub_one (n : ℕ) (hn : 1 ≤ n) :
    padicValNat 2 (Nat.choose (2 * n - 1) n) = binaryDigitSum n - 1 := by
  have hle : n ≤ 2 * n - 1 := by omega
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits
    (p := 2) (k := n) (n := 2 * n - 1) hle
  norm_num at h
  change padicValNat 2 (Nat.choose (2 * n - 1) n) =
    binaryDigitSum n + binaryDigitSum (2 * n - 1 - n) -
      binaryDigitSum (2 * n - 1) at h
  have htopSum :
      binaryDigitSum (2 * n - 1) = binaryDigitSum (n - 1) + 1 := by
    rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega,
      binaryDigitSum_two_mul_add_one]
  rw [show 2 * n - 1 - n = n - 1 by omega, htopSum] at h
  calc
    padicValNat 2 (Nat.choose (2 * n - 1) n) =
        binaryDigitSum n + binaryDigitSum (n - 1) -
          (binaryDigitSum (n - 1) + 1) := h
    _ = binaryDigitSum (n - 1) + binaryDigitSum n -
          (binaryDigitSum (n - 1) + 1) := by
            rw [add_comm (binaryDigitSum n)]
    _ = binaryDigitSum n - 1 :=
      Nat.add_sub_add_left (binaryDigitSum (n - 1)) (binaryDigitSum n) 1

/-- Exact Catalan valuation (blueprint `lem:nu2`): for `n ≥ 1`,
`ν₂(C_{n-1}) = s₂(n)-1`. -/
theorem catalan_two_adic_valuation (n : ℕ) (hn : 1 ≤ n) :
    padicValNat 2 (catalan (n - 1)) = binaryDigitSum n - 1 := by
  rw [catalan_eq_centralBinom_div,
    padicValNat.div_of_dvd (Nat.succ_dvd_centralBinom (n - 1)),
    Nat.centralBinom_eq_two_mul_choose, padicValNat_centralChoose]
  rw [show n - 1 + 1 = n by omega]
  exact binaryDigitSum_pred_sub_padicValNat n hn

/-- Exact determinantal-degree valuation (blueprint `lem:nu2`): for `d ≥ 4`,
`ν₂(Δ_d) = 2(s₂(d-1)-1)`. -/
theorem detDegree_two_adic_valuation (d : ℕ) (hd : 4 ≤ d) :
    padicValNat 2 (detDegree d) = 2 * (binaryDigitSum (d - 1) - 1) := by
  have hchoose0 : Nat.choose (2 * d - 3) (d - 1) ≠ 0 :=
    Nat.choose_ne_zero (by omega)
  have hcat0 : catalan (d - 2) ≠ 0 := by
    intro hzero
    have h := succ_mul_catalan_eq_centralBinom (d - 2)
    rw [hzero, mul_zero] at h
    exact (Nat.centralBinom_ne_zero (d - 2)) h.symm
  rw [detDegree, padicValNat.mul hchoose0 hcat0]
  rw [show 2 * d - 3 = 2 * (d - 1) - 1 by omega,
    padicValNat_choose_two_mul_sub_one (d - 1) (by omega),
    show d - 2 = d - 1 - 1 by omega,
    catalan_two_adic_valuation (d - 1) (by omega)]
  omega

private theorem catalan_even_succ_mod_two (k : ℕ) :
    (catalan (2 * k + 2) : ZMod 2) = 0 := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, catalan_succ]
  push_cast
  let flip : Fin (2 * k + 2) → Fin (2 * k + 2) := fun i =>
    ⟨2 * k + 1 - i, by omega⟩
  refine Finset.sum_involution (s := Finset.univ)
    (fun i _ => flip i) ?_ ?_ ?_ ?_
  · intro i hi
    have hil : (i : ℕ) ≤ 2 * k + 1 := by omega
    have hflip : 2 * k + 1 - (2 * k + 1 - (i : ℕ)) = i := Nat.sub_sub_self hil
    change (catalan i : ZMod 2) * catalan (2 * k + 1 - i) +
      catalan (2 * k + 1 - i) * catalan (2 * k + 1 - (2 * k + 1 - i)) = 0
    rw [hflip, mul_comm]
    exact CharTwo.add_self_eq_zero _
  · intro i hi hne
    have hil : (i : ℕ) ≤ 2 * k + 1 := by omega
    change flip i ≠ i
    intro h
    have hval := congrArg Fin.val h
    simp only [flip] at hval
    omega
  · simp
  · intro i hi
    apply Fin.ext
    simp only [flip]
    exact Nat.sub_sub_self (by omega)

private theorem catalan_odd_succ_mod_two (k : ℕ) :
    (catalan (2 * k + 1) : ZMod 2) = catalan k := by
  rw [show 2 * k + 1 = 2 * k + 1 by rfl, catalan_succ]
  push_cast
  let center : Fin (2 * k + 1) := ⟨k, by omega⟩
  let flip : Fin (2 * k + 1) → Fin (2 * k + 1) := fun i =>
    ⟨2 * k - i, by omega⟩
  have hcancel :
      ∑ i ∈ (Finset.univ.erase center),
          (catalan i : ZMod 2) * catalan (2 * k - i) = 0 := by
    refine Finset.sum_involution (s := Finset.univ.erase center)
      (fun i _ => flip i) ?_ ?_ ?_ ?_
    · intro i hi
      have hil : (i : ℕ) ≤ 2 * k := by omega
      have hflip : 2 * k - (2 * k - (i : ℕ)) = i := Nat.sub_sub_self hil
      change (catalan i : ZMod 2) * catalan (2 * k - i) +
        catalan (2 * k - i) * catalan (2 * k - (2 * k - i)) = 0
      rw [hflip, mul_comm]
      exact CharTwo.add_self_eq_zero _
    · intro i hi hne h
      have hval := congrArg Fin.val h
      simp only [flip] at hval
      have hic : (i : ℕ) ≠ k := by
        intro hik
        apply (Finset.mem_erase.mp hi).1
        apply Fin.ext
        simpa [center] using hik
      omega
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h
      have hval := congrArg Fin.val h
      simp only [flip, center] at hval
      have hic : (i : ℕ) ≠ k := by
        intro hik
        apply (Finset.mem_erase.mp hi).1
        apply Fin.ext
        simpa [center] using hik
      omega
    · intro i hi
      apply Fin.ext
      simp only [flip]
      exact Nat.sub_sub_self (by omega)
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ center), hcancel, zero_add]
  have hsquare : (catalan k : ZMod 2) * catalan k = catalan k := by
    rcases CharTwo.natCast_cases (R := ZMod 2) (catalan k) with h | h <;> rw [h] <;> simp
  simpa [center, two_mul] using hsquare

private theorem catalan_odd_iff_succ_pow_two (m : ℕ) :
    Odd (catalan m) ↔ ∃ k : ℕ, m + 1 = 2 ^ k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      obtain ⟨k, hk | hk⟩ := m.even_or_odd'
      · subst m
        cases k with
        | zero =>
            constructor
            · intro
              exact ⟨0, by simp⟩
            · intro
              simp
        | succ k =>
            constructor
            · intro hodd
              rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hodd
              rw [← ZMod.natCast_eq_one_iff_odd, catalan_even_succ_mod_two] at hodd
              exact (zero_ne_one hodd).elim
            · rintro ⟨ν, hν⟩
              cases ν with
              | zero => simp at hν
              | succ ν =>
                  rw [pow_succ] at hν
                  omega
      · subst m
        rw [← ZMod.natCast_eq_one_iff_odd, catalan_odd_succ_mod_two,
          ZMod.natCast_eq_one_iff_odd, ih k (by omega)]
        constructor
        · rintro ⟨ν, hν⟩
          refine ⟨ν + 1, ?_⟩
          rw [pow_succ]
          omega
        · rintro ⟨ν, hν⟩
          cases ν with
          | zero => simp at hν
          | succ ν =>
              refine ⟨ν, ?_⟩
              rw [pow_succ] at hν
              omega

/-- `catalan (n−1)` is odd iff `n` is a power of two.
(2-adic valuation: `ν₂ (catalan m) = α(m+1) − 1`, Kummer.) -/
theorem catalan_odd_iff_pow2 (n : ℕ) (hn : 1 ≤ n) :
    Odd (catalan (n - 1)) ↔ ∃ ν : ℕ, n = 2 ^ ν := by
  have hsub : n - 1 + 1 = n := by omega
  simpa only [hsub] using catalan_odd_iff_succ_pow_two (n - 1)

private theorem choose_double_succ_double_mod_two (a b : ℕ) :
    (Nat.choose (2 * a + 1) (2 * b) : ZMod 2) = Nat.choose a b := by
  rw [ZMod.natCast_eq_natCast_iff]
  have hdiva : (2 * a + 1) / 2 = a := by
    calc
      (2 * a + 1) / 2 = (1 + 2 * a) / 2 := by rw [add_comm]
      _ = 1 / 2 + a := Nat.add_mul_div_left 1 a zero_lt_two
      _ = a := by omega
  have hdivb : (2 * b) / 2 = b := Nat.mul_div_cancel_left b zero_lt_two
  simpa [hdiva, hdivb] using
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2 * a + 1) (k := 2 * b) (p := 2))

private theorem choose_double_succ_double_odd_iff (a b : ℕ) :
    Odd (Nat.choose (2 * a + 1) (2 * b)) ↔ Odd (Nat.choose a b) := by
  rw [← ZMod.natCast_eq_one_iff_odd, ← ZMod.natCast_eq_one_iff_odd,
    choose_double_succ_double_mod_two]

private theorem choose_twice_pow_sub_one_odd :
    ∀ k : ℕ, Odd (Nat.choose (2 * 2 ^ k - 1) (2 ^ k))
  | 0 => by norm_num
  | k + 1 => by
      have ih := choose_twice_pow_sub_one_odd k
      have hstep :=
        (choose_double_succ_double_odd_iff (2 * 2 ^ k - 1) (2 ^ k)).2 ih
      have hbot : 2 * 2 ^ k = 2 ^ (k + 1) := by
        rw [pow_succ]
        omega
      have hs : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 two_pos
      have houter : 2 * (2 ^ (k + 1) - 1) + 1 = 2 * 2 ^ (k + 1) - 1 := by omega
      simpa only [hbot, houter] using hstep

/-- `Δ_d` is odd iff `d−1` is a power of two
(`ν₂(Δ_d) = 2(α(d−1) − 1)`; blueprint lem:nu2). -/
theorem detDegree_odd_iff (d : ℕ) (hd : 4 ≤ d) :
    Odd (detDegree d) ↔ ∃ k : ℕ, d - 1 = 2 ^ k := by
  have hn : 1 ≤ d - 1 := by omega
  have hidx : d - 1 - 1 = d - 2 := by omega
  constructor
  · intro hodd
    have hcat : Odd (catalan (d - 2)) := by
      exact (Nat.odd_mul.mp
        (show Odd (Nat.choose (2 * d - 3) (d - 1) * catalan (d - 2)) from hodd)).2
    exact (catalan_odd_iff_pow2 (d - 1) hn).1 (by simpa only [hidx] using hcat)
  · rintro ⟨k, hk⟩
    have hcat0 := (catalan_odd_iff_pow2 (d - 1) hn).2 ⟨k, hk⟩
    have hcat : Odd (catalan (d - 2)) := by simpa only [hidx] using hcat0
    have htop : 2 * d - 3 = 2 * 2 ^ k - 1 := by omega
    have hchoose : Odd (Nat.choose (2 * d - 3) (d - 1)) := by
      rw [htop, hk]
      exact choose_twice_pow_sub_one_odd k
    exact hchoose.mul hcat

end PhaseRetrieval
