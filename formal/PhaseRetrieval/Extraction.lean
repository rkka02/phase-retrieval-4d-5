/-
Even resonance escape — the ANALYTIC EXTRACTION, formalized (v1.2 target:
eliminate `ax_escape_extraction`).

Strategy (calculus-free reparametrization): put the rotating line at
`ζ = exp(φ i)` and expand every secant value as the finite sine sum
  Δ_{ζ s}(U, V) = ∑_{k,l} U_k V_l s^{k+l} sin((k−l)φ).
Around the resonance `φ = π/2` this gives an *exact* first-order expansion
with an explicitly bounded remainder (elementary `sin`/`cos` inequalities;
no derivatives, no Taylor's theorem).  The only analytic ingredient left in
the whole extraction is one compact-subsequence argument.

This file, part 1: the sine expansion, the resonant value `E₀`, the
first-jet coefficient `D`, and the odd structure `E₀(s) = s·R(s²)` with an
explicit polynomial `R` of degree ≤ d−2.

No axioms are used in this file.
-/
import PhaseRetrieval.EvenEscape
import PhaseRetrieval.ZeroFlip

open Polynomial

namespace PhaseRetrieval

noncomputable section

/-! ### Coefficient vectors and their polynomials -/

/-- The polynomial with coefficient vector `x : Fin d → ℝ`. -/
def polyVec {d : ℕ} (x : Fin d → ℝ) : Polynomial ℝ :=
  ∑ k : Fin d, Polynomial.C (x k) * Polynomial.X ^ (k : ℕ)

lemma polyVec_natDegree_le {d : ℕ} (x : Fin d → ℝ) :
    (polyVec x).natDegree ≤ d - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro k _
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Polynomial.natDegree_X_pow]
  omega

lemma polyVec_coeff_lt {d : ℕ} (x : Fin d → ℝ) (k : Fin d) :
    (polyVec x).coeff (k : ℕ) = x k := by
  unfold polyVec
  rw [Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have : ((k : ℕ) = (j : ℕ)) ↔ False := by
      constructor
      · intro h; exact hjk (Fin.ext h.symm)
      · exact False.elim
    simp [this.mp]
    intro h
    exact absurd (Fin.ext h.symm) hjk
  · intro h
    exact absurd (Finset.mem_univ k) h

lemma polyVec_coeff_ge {d : ℕ} (x : Fin d → ℝ) {m : ℕ} (hm : d ≤ m) :
    (polyVec x).coeff m = 0 := by
  unfold polyVec
  rw [Polynomial.finset_sum_coeff]
  refine Finset.sum_eq_zero ?_
  intro k _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have : ¬ (m = (k : ℕ)) := by omega
  simp [this]

lemma polyVec_injective_on {d : ℕ} (x y : Fin d → ℝ)
    (h : polyVec x = polyVec y) : x = y := by
  funext k
  have := congrArg (fun p : Polynomial ℝ => p.coeff (k : ℕ)) h
  simpa [polyVec_coeff_lt] using this

/-- `evalC` of a coefficient-vector polynomial is the plain power sum. -/
lemma evalC_polyVec {d : ℕ} (z : ℂ) (x : Fin d → ℝ) :
    evalC z (polyVec x) = ∑ k : Fin d, (x k : ℂ) * z ^ (k : ℕ) := by
  unfold polyVec evalC
  rw [Polynomial.map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  simp [Polynomial.aeval_C]

/-! ### The sine expansion of rotated secant values -/

lemma im_ofReal_mul_exp (r θ : ℝ) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
  rw [Complex.exp_mul_I]
  simp [Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma conj_exp_ofReal_mul_I (θ : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I))
      = Complex.exp (-((θ : ℂ) * Complex.I)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- The central bridge: the secant form at the rotated point `exp(φ i)·s`
is the finite sine sum. -/
theorem delta_exp_eq_sinSum {d : ℕ} (φ s : ℝ) (x y : Fin d → ℝ) :
    Delta (Complex.exp ((φ : ℂ) * Complex.I) * (s : ℂ)) (polyVec x) (polyVec y)
      = ∑ k : Fin d, ∑ l : Fin d,
          x k * y l * s ^ ((k : ℕ) + (l : ℕ))
            * Real.sin ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * φ) := by
  set z : ℂ := Complex.exp ((φ : ℂ) * Complex.I) * (s : ℂ) with hz
  set w : ℂ := Complex.exp (-((φ : ℂ) * Complex.I)) * (s : ℂ) with hw
  have hzbar : (starRingEnd ℂ) z = w := by
    rw [hz, hw, map_mul, conj_exp_ofReal_mul_I, Complex.conj_ofReal]
  unfold Delta
  rw [hzbar, evalC_polyVec, evalC_polyVec, Finset.sum_mul_sum, Complex.im_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl ?_
  intro l _
  have hexp : Complex.exp (((k : ℕ) : ℂ) * ((φ : ℂ) * Complex.I))
      * Complex.exp (((l : ℕ) : ℂ) * -((φ : ℂ) * Complex.I))
      = Complex.exp ((((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * φ : ℝ) : ℂ)
          * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hterm :
      (x k : ℂ) * z ^ (k : ℕ) * ((y l : ℂ) * w ^ (l : ℕ))
      = ((x k * y l * s ^ ((k : ℕ) + (l : ℕ)) : ℝ) : ℂ)
        * Complex.exp ((((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * φ : ℝ) : ℂ)
            * Complex.I) := by
    calc (x k : ℂ) * z ^ (k : ℕ) * ((y l : ℂ) * w ^ (l : ℕ))
        = (x k : ℂ) * (y l : ℂ) * ((s : ℂ) ^ (k : ℕ) * (s : ℂ) ^ (l : ℕ))
            * (Complex.exp (((k : ℕ) : ℂ) * ((φ : ℂ) * Complex.I))
              * Complex.exp (((l : ℕ) : ℂ) * -((φ : ℂ) * Complex.I))) := by
          rw [hz, hw, mul_pow, mul_pow, ← Complex.exp_nat_mul,
            ← Complex.exp_nat_mul]
          ring
      _ = ((x k * y l * s ^ ((k : ℕ) + (l : ℕ)) : ℝ) : ℂ)
            * Complex.exp ((((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * φ : ℝ) : ℂ)
                * Complex.I) := by
          rw [hexp, ← pow_add]
          push_cast
          ring
  rw [hterm, im_ofReal_mul_exp]

/-! ### The resonant value, the jet coefficient, and the odd structure -/

/-- The resonant secant value `E₀(x, y, s)` — the sine sum at `φ = π/2`. -/
def resVal {d : ℕ} (x y : Fin d → ℝ) (s : ℝ) : ℝ :=
  ∑ k : Fin d, ∑ l : Fin d,
    x k * y l * s ^ ((k : ℕ) + (l : ℕ))
      * Real.sin ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / 2))

/-- The first-jet coefficient `D(x, y, s)`: the exact linear-in-`δ`
coefficient of the sine sum at `φ = π/2 − δ`. -/
def jetCoeff {d : ℕ} (x y : Fin d → ℝ) (s : ℝ) : ℝ :=
  ∑ k : Fin d, ∑ l : Fin d,
    x k * y l * s ^ ((k : ℕ) + (l : ℕ))
      * ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))
          * Real.cos ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / 2)))

/-- The resonant value as a polynomial in `s`. -/
def resPoly {d : ℕ} (x y : Fin d → ℝ) : Polynomial ℝ :=
  ∑ k : Fin d, ∑ l : Fin d,
    Polynomial.C (x k * y l
        * Real.sin ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / 2)))
      * Polynomial.X ^ ((k : ℕ) + (l : ℕ))

lemma resPoly_eval {d : ℕ} (x y : Fin d → ℝ) (s : ℝ) :
    (resPoly x y).eval s = resVal x y s := by
  unfold resPoly resVal
  rw [Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl ?_
  intro l _
  simp
  ring

/-- The sine of a half-integer multiple of `π` vanishes at even numerators:
if `k + l` is even then `k − l` is even and `sin((k−l)π/2) = 0`. -/
lemma sin_half_pi_mul_eq_zero_of_even {k l : ℕ} (h : Even (k + l)) :
    Real.sin ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / 2)) = 0 := by
  have h' : Even ((k : ℤ) + (l : ℤ)) := by exact_mod_cast h
  have hkl : Even ((k : ℤ) - (l : ℤ)) := Int.even_sub.mpr (Int.even_add.mp h')
  obtain ⟨t, ht⟩ := hkl
  have ht2 : (k : ℤ) - (l : ℤ) = 2 * t := by omega
  have hcast : (((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) = 2 * (t : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) ht2
    push_cast at this
    linarith
  rw [hcast]
  rw [show 2 * (t : ℝ) * (Real.pi / 2) = (t : ℝ) * Real.pi by ring]
  exact_mod_cast Real.sin_int_mul_pi t

lemma resPoly_coeff_even {d : ℕ} (x y : Fin d → ℝ) {m : ℕ} (hm : Even m) :
    (resPoly x y).coeff m = 0 := by
  unfold resPoly
  rw [Polynomial.finset_sum_coeff]
  refine Finset.sum_eq_zero ?_
  intro k _
  rw [Polynomial.finset_sum_coeff]
  refine Finset.sum_eq_zero ?_
  intro l _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hkl : m = (k : ℕ) + (l : ℕ)
  · rw [if_pos hkl]
    rw [sin_half_pi_mul_eq_zero_of_even (hkl ▸ hm)]
    ring
  · rw [if_neg hkl, mul_zero]

lemma resPoly_natDegree_le {d : ℕ} (hd : 1 ≤ d) (x y : Fin d → ℝ) :
    (resPoly x y).natDegree ≤ 2 * d - 3 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  by_cases hme : Even m
  · exact resPoly_coeff_even x y hme
  · -- odd m > 2d−3 means m ≥ 2d−1 > any k+l ≤ 2d−2
    unfold resPoly
    rw [Polynomial.finset_sum_coeff]
    refine Finset.sum_eq_zero ?_
    intro k _
    rw [Polynomial.finset_sum_coeff]
    refine Finset.sum_eq_zero ?_
    intro l _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hk := k.isLt
    have hl := l.isLt
    have : ¬ (m = (k : ℕ) + (l : ℕ)) := by
      rcases Nat.even_or_odd m with h | h
      · exact absurd h hme
      · obtain ⟨t, ht⟩ := h
        omega
    rw [if_neg this, mul_zero]

/-- The odd part extracted: `R(x,y)` with `resVal x y s = s · R.eval (s²)`. -/
def Rpoly {d : ℕ} (x y : Fin d → ℝ) : Polynomial ℝ :=
  Polynomial.contract 2 (resPoly x y).divX

lemma Rpoly_coeff {d : ℕ} (x y : Fin d → ℝ) (n : ℕ) :
    (Rpoly x y).coeff n = (resPoly x y).coeff (2 * n + 1) := by
  unfold Rpoly
  rw [Polynomial.coeff_contract (by norm_num), Polynomial.coeff_divX]
  ring_nf

lemma Rpoly_natDegree_le {d : ℕ} (hd : 1 ≤ d) (x y : Fin d → ℝ) :
    (Rpoly x y).natDegree ≤ d - 2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [Rpoly_coeff]
  by_cases hme : Even (2 * n + 1)
  · exact resPoly_coeff_even x y hme
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (resPoly_natDegree_le hd x y) (by omega))

lemma resPoly_eq_X_mul {d : ℕ} (x y : Fin d → ℝ) :
    resPoly x y = Polynomial.X * (Rpoly x y).comp (Polynomial.X ^ 2) := by
  have hdivX : (resPoly x y).divX = (Rpoly x y).comp (Polynomial.X ^ 2) := by
    have heven : ((resPoly x y).divX).comp (-Polynomial.X)
        = (resPoly x y).divX := by
      ext n
      rw [coeff_comp_neg_X, Polynomial.coeff_divX]
      rcases Nat.even_or_odd n with he | ho
      · rw [he.neg_one_pow, one_mul]
      · rw [resPoly_coeff_even x y ho.add_one]
        ring
    obtain ⟨E, hE⟩ := exists_comp_sq_of_comp_neg_eq_self _ heven
    have hEc : E = Polynomial.contract 2 (resPoly x y).divX := by
      ext n
      rw [Polynomial.coeff_contract (by norm_num)]
      have h2 : (resPoly x y).divX.coeff (n * 2)
          = (E.comp (Polynomial.X ^ 2)).coeff (n * 2) := by rw [hE]
      rw [h2, ← Polynomial.expand_eq_comp_X_pow,
        Polynomial.coeff_expand (by norm_num : 0 < 2)]
      simp
    rw [hE, hEc]
    rfl
  have h0 : (resPoly x y).coeff 0 = 0 :=
    resPoly_coeff_even x y (by simp : Even 0)
  calc resPoly x y
      = Polynomial.X * (resPoly x y).divX + Polynomial.C ((resPoly x y).coeff 0) :=
        (Polynomial.X_mul_divX_add _).symm
    _ = Polynomial.X * (Rpoly x y).comp (Polynomial.X ^ 2) := by
        rw [h0, hdivX]
        simp

/-- The structural identity: the resonant value is `s · R(s²)`. -/
theorem resVal_eq_mul {d : ℕ} (x y : Fin d → ℝ) (s : ℝ) :
    resVal x y s = s * (Rpoly x y).eval (s ^ 2) := by
  rw [← resPoly_eval, resPoly_eq_X_mul]
  simp [Polynomial.eval_comp]

/-! ### The exact first-order expansion with explicit remainder bound -/

/-- The sine sum itself, as a named function. -/
def sinSum {d : ℕ} (φ : ℝ) (x y : Fin d → ℝ) (s : ℝ) : ℝ :=
  ∑ k : Fin d, ∑ l : Fin d,
    x k * y l * s ^ ((k : ℕ) + (l : ℕ))
      * Real.sin ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * φ)

theorem delta_eq_sinSum {d : ℕ} (φ s : ℝ) (x y : Fin d → ℝ) :
    Delta (Complex.exp ((φ : ℂ) * Complex.I) * (s : ℂ)) (polyVec x) (polyVec y)
      = sinSum φ x y s :=
  delta_exp_eq_sinSum φ s x y

lemma sinSum_at_res {d : ℕ} (x y : Fin d → ℝ) (s : ℝ) :
    sinSum (Real.pi / 2) x y s = resVal x y s := rfl

/-- Elementary two-sided bounds: `|cos u − 1| ≤ u²/2`. -/
lemma abs_cos_sub_one_le (u : ℝ) : |Real.cos u - 1| ≤ u ^ 2 / 2 := by
  rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one u])]
  linarith [Real.one_sub_sq_div_two_le_cos (x := u)]

/-- Elementary bound: `|sin u − u| ≤ u²/2` for `|u| ≤ 1`. -/
lemma abs_sin_sub_self_le {u : ℝ} (hu : |u| ≤ 1) :
    |Real.sin u - u| ≤ u ^ 2 / 2 := by
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have hpos' : 0 < -u := by linarith
    have h1 : Real.sin (-u) < -u := Real.sin_lt hpos'
    have h2 : -u - (-u) ^ 3 / 6 < Real.sin (-u) := Real.sin_gt_sub_cube hpos'
    rw [Real.sin_neg] at h1 h2
    have hcube : (-u) ^ 3 ≤ (-u) ^ 2 := by
      have hle : -u ≤ 1 := by
        have := abs_of_neg hneg
        linarith [hu, this]
      nlinarith
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  · simp
  · have h1 : Real.sin u < u := Real.sin_lt hpos
    have h2 : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hpos
    have hcube : u ^ 3 ≤ u ^ 2 := by
      have hle : u ≤ 1 := by
        have := abs_of_pos hpos
        linarith [hu, this]
      nlinarith
    rw [abs_of_nonpos (by nlinarith)]
    nlinarith

/-- Per-frequency first-order bound around the resonance. -/
lemma sin_shift_bound {m δ : ℝ} (hmδ : |m * δ| ≤ 1) :
    |Real.sin (m * (Real.pi / 2 - δ)) - Real.sin (m * (Real.pi / 2))
      + δ * (m * Real.cos (m * (Real.pi / 2)))| ≤ (m * δ) ^ 2 := by
  rw [show m * (Real.pi / 2 - δ) = m * (Real.pi / 2) - m * δ by ring,
    Real.sin_sub]
  have hcos := abs_cos_sub_one_le (m * δ)
  have hsin := abs_sin_sub_self_le hmδ
  calc |Real.sin (m * (Real.pi / 2)) * Real.cos (m * δ)
        - Real.cos (m * (Real.pi / 2)) * Real.sin (m * δ)
        - Real.sin (m * (Real.pi / 2))
        + δ * (m * Real.cos (m * (Real.pi / 2)))|
      = |Real.sin (m * (Real.pi / 2)) * (Real.cos (m * δ) - 1)
          - Real.cos (m * (Real.pi / 2)) * (Real.sin (m * δ) - m * δ)| := by
        ring_nf
    _ ≤ |Real.sin (m * (Real.pi / 2)) * (Real.cos (m * δ) - 1)|
          + |Real.cos (m * (Real.pi / 2)) * (Real.sin (m * δ) - m * δ)| := by
        exact abs_sub _ _
    _ ≤ 1 * ((m * δ) ^ 2 / 2) + 1 * ((m * δ) ^ 2 / 2) := by
        refine add_le_add ?_ ?_
        · rw [abs_mul]
          exact mul_le_mul (Real.abs_sin_le_one _) hcos (abs_nonneg _)
            (by norm_num)
        · rw [abs_mul]
          exact mul_le_mul (Real.abs_cos_le_one _) hsin (abs_nonneg _)
            (by norm_num)
    _ = (m * δ) ^ 2 := by ring

/-- **Uniform first-order expansion.**  For coefficient-bounded pairs, the
sine sum near the resonance is `E₀ − δ·D` up to an explicitly bounded
`O(δ²)` remainder — no calculus, only `sin`/`cos` inequalities. -/
theorem sinSum_first_order {d : ℕ} (hd : 1 ≤ d) (x y : Fin d → ℝ)
    (hx : ∀ k, |x k| ≤ 1) (hy : ∀ l, |y l| ≤ 1) {s δ : ℝ}
    (hs : |s| ≤ (d : ℝ)) (hδ : |δ| * (d : ℝ) ≤ 1) :
    |sinSum (Real.pi / 2 - δ) x y s - resVal x y s + δ * jetCoeff x y s|
      ≤ (d : ℝ) ^ (2 * d + 2) * δ ^ 2 := by
  have hcombine :
      sinSum (Real.pi / 2 - δ) x y s - resVal x y s + δ * jetCoeff x y s
      = ∑ k : Fin d, ∑ l : Fin d,
          x k * y l * s ^ ((k : ℕ) + (l : ℕ))
            * (Real.sin ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / 2 - δ))
              - Real.sin ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / 2))
              + δ * ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))
                  * Real.cos ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))
                      * (Real.pi / 2)))) := by
    unfold sinSum resVal jetCoeff
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro l _
    ring
  rw [hcombine]
  have hbound : ∀ k : Fin d, ∀ l : Fin d,
      |x k * y l * s ^ ((k : ℕ) + (l : ℕ))
        * (Real.sin ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / 2 - δ))
          - Real.sin ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / 2))
          + δ * ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))
              * Real.cos ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / 2))))|
      ≤ (d : ℝ) ^ (2 * d) * δ ^ 2 := by
    intro k l
    set m : ℝ := (((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) with hm
    have hmabs : |m| ≤ (d : ℝ) := by
      rw [hm, abs_sub_le_iff]
      constructor
      · have : ((k : ℕ) : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast le_of_lt k.isLt
        have h0 : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      · have : ((l : ℕ) : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast le_of_lt l.isLt
        have h0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
    have hmδ : |m * δ| ≤ 1 := by
      rw [abs_mul]
      calc |m| * |δ| ≤ (d : ℝ) * |δ| := by
            exact mul_le_mul_of_nonneg_right hmabs (abs_nonneg _)
        _ = |δ| * (d : ℝ) := by ring
        _ ≤ 1 := hδ
    have hshift := sin_shift_bound hmδ
    rw [abs_mul]
    have hcoef : |x k * y l * s ^ ((k : ℕ) + (l : ℕ))|
        ≤ (d : ℝ) ^ (2 * d - 2) := by
      rw [abs_mul, abs_mul]
      have hsk : |s ^ ((k : ℕ) + (l : ℕ))| ≤ (d : ℝ) ^ (2 * d - 2) := by
        rw [abs_pow]
        calc |s| ^ ((k : ℕ) + (l : ℕ)) ≤ (d : ℝ) ^ ((k : ℕ) + (l : ℕ)) := by
              exact pow_le_pow_left₀ (abs_nonneg _) hs _
          _ ≤ (d : ℝ) ^ (2 * d - 2) := by
              apply pow_le_pow_right₀ (by exact_mod_cast hd)
              have := k.isLt
              have := l.isLt
              omega
      calc |x k| * |y l| * |s ^ ((k : ℕ) + (l : ℕ))|
          ≤ 1 * 1 * ((d : ℝ) ^ (2 * d - 2)) := by
            gcongr
            · exact hx k
            · exact hy l
        _ = (d : ℝ) ^ (2 * d - 2) := by ring
    calc |x k * y l * s ^ ((k : ℕ) + (l : ℕ))|
          * |Real.sin (m * (Real.pi / 2 - δ)) - Real.sin (m * (Real.pi / 2))
              + δ * (m * Real.cos (m * (Real.pi / 2)))|
        ≤ (d : ℝ) ^ (2 * d - 2) * ((m * δ) ^ 2) := by
          exact mul_le_mul hcoef hshift (abs_nonneg _)
            (by positivity)
      _ ≤ (d : ℝ) ^ (2 * d - 2) * ((d : ℝ) ^ 2 * δ ^ 2) := by
          have hm2 : m ^ 2 ≤ (d : ℝ) ^ 2 := by
            rw [← sq_abs m]
            exact pow_le_pow_left₀ (abs_nonneg _) hmabs 2
          have : (m * δ) ^ 2 ≤ (d : ℝ) ^ 2 * δ ^ 2 := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right hm2 (sq_nonneg δ)
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = (d : ℝ) ^ (2 * d) * δ ^ 2 := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega
  calc |∑ k : Fin d, ∑ l : Fin d,
        x k * y l * s ^ ((k : ℕ) + (l : ℕ))
          * (Real.sin ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / 2 - δ))
            - Real.sin ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / 2))
            + δ * ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))
                * Real.cos ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / 2))))|
      ≤ ∑ k : Fin d, ∑ l : Fin d, (d : ℝ) ^ (2 * d) * δ ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum ?_
        intro k _
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun l _ => hbound k l
    _ = (d : ℝ) ^ 2 * ((d : ℝ) ^ (2 * d) * δ ^ 2) := by
        rw [Finset.sum_const, Finset.sum_const]
        simp [Finset.card_univ]
        ring
    _ = (d : ℝ) ^ (2 * d + 2) * δ ^ 2 := by
        rw [pow_add]
        ring

/-! ### `evalC` toolbox -/

lemma evalC_mul (z : ℂ) (P Q : Polynomial ℝ) :
    evalC z (P * Q) = evalC z P * evalC z Q := by
  unfold evalC
  rw [Polynomial.map_mul, map_mul]

lemma evalC_add (z : ℂ) (P Q : Polynomial ℝ) :
    evalC z (P + Q) = evalC z P + evalC z Q := by
  unfold evalC
  rw [Polynomial.map_add, map_add]

lemma evalC_sub (z : ℂ) (P Q : Polynomial ℝ) :
    evalC z (P - Q) = evalC z P - evalC z Q := by
  unfold evalC
  rw [Polynomial.map_sub, map_sub]

lemma evalC_X (z : ℂ) : evalC z Polynomial.X = z := by
  unfold evalC
  rw [Polynomial.map_X]
  simp

lemma evalC_comp (z : ℂ) (P Q : Polynomial ℝ) :
    evalC z (P.comp Q) = evalC (evalC z Q) P := by
  unfold evalC
  rw [Polynomial.map_comp, Polynomial.aeval_comp]

lemma evalC_comp_neg_X (z : ℂ) (P : Polynomial ℝ) :
    evalC z (P.comp (-Polynomial.X)) = evalC (-z) P := by
  rw [evalC_comp]
  congr 1
  unfold evalC
  rw [Polynomial.map_neg, Polynomial.map_X]
  simp

lemma evalC_comp_X_sq (z : ℂ) (P : Polynomial ℝ) :
    evalC z (P.comp (Polynomial.X ^ 2)) = evalC (z ^ 2) P := by
  rw [evalC_comp]
  congr 1
  unfold evalC
  rw [Polynomial.map_pow, Polynomial.map_X]
  simp

lemma evalC_ofReal (r : ℝ) (P : Polynomial ℝ) :
    evalC (r : ℂ) P = ((P.eval r : ℝ) : ℂ) := by
  unfold evalC
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap ℂ ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    ext x
    simp
  rw [hcomp, show ((r : ℝ) : ℂ) = algebraMap ℝ ℂ r from rfl,
    Polynomial.eval₂_at_apply]
  rfl

lemma evalC_zero_poly (z : ℂ) : evalC z (0 : Polynomial ℝ) = 0 := by
  unfold evalC
  simp

/-- A real polynomial whose complexification vanishes on the whole imaginary
axis is zero. -/
lemma eq_zero_of_forall_evalC_I_mul (P : Polynomial ℝ)
    (h : ∀ s : ℝ, evalC (Complex.I * (s : ℂ)) P = 0) : P = 0 := by
  have hmap : P.map (algebraMap ℝ ℂ) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hsub : Set.range (fun s : ℝ => Complex.I * (s : ℂ))
        ⊆ {z : ℂ | (P.map (algebraMap ℝ ℂ)).IsRoot z} := by
      rintro z ⟨s, rfl⟩
      have hval := h s
      unfold evalC at hval
      show (P.map (algebraMap ℝ ℂ)).eval (Complex.I * (s : ℂ)) = 0
      rw [← Polynomial.coe_aeval_eq_eval]
      exact hval
    refine Set.Infinite.mono hsub ?_
    apply Set.infinite_range_of_injective
    intro a b hab
    have := congrArg Complex.im hab
    simpa using this
  have hinj : Function.Injective (algebraMap ℝ ℂ) := by
    intro a b hab
    exact_mod_cast hab
  exact Polynomial.map_injective _ hinj (by rw [hmap, Polynomial.map_zero])

/-! ### From vanishing resonant values to the half-turn kernel -/

lemma exp_pi_div_two_mul_I :
    Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero,
    Complex.ofReal_one]
  ring

/-- The resonant value is the secant form at the point `i·s`. -/
lemma resVal_eq_delta_I {d : ℕ} (x y : Fin d → ℝ) (s : ℝ) :
    resVal x y s = Delta (Complex.I * (s : ℂ)) (polyVec x) (polyVec y) := by
  rw [← sinSum_at_res, ← delta_eq_sinSum, exp_pi_div_two_mul_I]

/-- Vanishing of all resonant values forces the half-turn identity. -/
theorem halfTurn_of_resVal_zero {d : ℕ} (x y : Fin d → ℝ)
    (h : ∀ s : ℝ, resVal x y s = 0) :
    (polyVec x) * (polyVec y).comp (-Polynomial.X)
      = (polyVec x).comp (-Polynomial.X) * (polyVec y) := by
  set U := polyVec x with hU
  set V := polyVec y with hV
  set P : Polynomial ℝ := U * V.comp (-Polynomial.X)
    - U.comp (-Polynomial.X) * V with hP
  have hzero : P = 0 := by
    apply eq_zero_of_forall_evalC_I_mul
    intro s
    have hdelta : Delta (Complex.I * (s : ℂ)) U V = 0 := by
      rw [← resVal_eq_delta_I]
      exact h s
    -- the P-value is `w − conj w = 2i·Δ`
    have hconj : (starRingEnd ℂ) (Complex.I * (s : ℂ)) = -(Complex.I * (s : ℂ)) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    have hw : evalC (Complex.I * (s : ℂ)) P
        = evalC (Complex.I * (s : ℂ)) U * evalC (-(Complex.I * (s : ℂ))) V
          - evalC (-(Complex.I * (s : ℂ))) U * evalC (Complex.I * (s : ℂ)) V := by
      rw [hP, evalC_sub, evalC_mul, evalC_mul, evalC_comp_neg_X, evalC_comp_neg_X]
    rw [hw]
    have hcU : evalC (-(Complex.I * (s : ℂ))) U
        = (starRingEnd ℂ) (evalC (Complex.I * (s : ℂ)) U) := by
      rw [← hconj, evalC_conj]
    have hcV : evalC (-(Complex.I * (s : ℂ))) V
        = (starRingEnd ℂ) (evalC (Complex.I * (s : ℂ)) V) := by
      rw [← hconj, evalC_conj]
    rw [hcU, hcV]
    set a := evalC (Complex.I * (s : ℂ)) U
    set b := evalC (Complex.I * (s : ℂ)) V
    have him : (a * (starRingEnd ℂ) b).im = 0 := by
      have : Delta (Complex.I * (s : ℂ)) U V
          = (a * evalC ((starRingEnd ℂ) (Complex.I * (s : ℂ))) V).im := rfl
      rw [this, hconj, hcV] at hdelta
      exact hdelta
    have hkey : a * (starRingEnd ℂ) b - (starRingEnd ℂ) a * b
        = 2 * Complex.I * ((a * (starRingEnd ℂ) b).im : ℂ) := by
      have hb : (starRingEnd ℂ) a * b
          = (starRingEnd ℂ) (a * (starRingEnd ℂ) b) := by
        rw [map_mul]
        simp
      rw [hb]
      set w := a * (starRingEnd ℂ) b
      rw [Complex.sub_conj]
      simp
      ring
    rw [hkey, him]
    simp
  have : U * V.comp (-Polynomial.X) - U.comp (-Polynomial.X) * V = 0 := hzero
  linear_combination this

/-! ### Even/odd decomposition of the common factor and the norm polynomial -/

lemma comp_neg_X_comp_neg_X (p : Polynomial ℝ) :
    (p.comp (-Polynomial.X)).comp (-Polynomial.X) = p := by
  rw [Polynomial.comp_assoc]
  simp

lemma odd_coeff_even_eq_zero {p : Polynomial ℝ}
    (hodd : p.comp (-Polynomial.X) = -p) {m : ℕ} (hm : Even m) :
    p.coeff m = 0 := by
  have := congrArg (fun q : Polynomial ℝ => q.coeff m) hodd
  simp only [Polynomial.coeff_neg] at this
  rw [coeff_comp_neg_X, hm.neg_one_pow, one_mul] at this
  linarith

/-- Even/odd split of an arbitrary real polynomial through `X²`:
`p = pe(X²) + X·po(X²)`. -/
lemma exists_even_odd_split (p : Polynomial ℝ) :
    ∃ pe po : Polynomial ℝ,
      p = pe.comp (Polynomial.X ^ 2) + Polynomial.X * po.comp (Polynomial.X ^ 2) ∧
      2 * pe.natDegree ≤ p.natDegree ∧
      (po ≠ 0 → 2 * po.natDegree + 1 ≤ p.natDegree) := by
  classical
  set pE : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * (p + p.comp (-Polynomial.X))
    with hpE
  set pO : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * (p - p.comp (-Polynomial.X))
    with hpO
  have hsplit : p = pE + pO := by
    rw [hpE, hpO, ← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul,
      ← smul_add]
    rw [show (p + p.comp (-Polynomial.X)) + (p - p.comp (-Polynomial.X))
        = (2 : ℝ) • p by rw [two_smul]; ring]
    rw [smul_smul]
    norm_num
  have hEdeg : pE.natDegree ≤ p.natDegree := by
    rw [hpE]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    rw [max_le_iff]
    refine ⟨le_rfl, ?_⟩
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg,
      Polynomial.natDegree_X, mul_one]
  have hOdeg : pO.natDegree ≤ p.natDegree := by
    rw [hpO]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    rw [max_le_iff]
    refine ⟨le_rfl, ?_⟩
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg,
      Polynomial.natDegree_X, mul_one]
  have hEeven : pE.comp (-Polynomial.X) = pE := by
    rw [hpE, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.C_comp,
      comp_neg_X_comp_neg_X]
    ring
  have hOodd : pO.comp (-Polynomial.X) = -pO := by
    rw [hpO, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp,
      comp_neg_X_comp_neg_X]
    ring
  obtain ⟨pe, hpe⟩ := exists_comp_sq_of_comp_neg_eq_self pE hEeven
  have hO0 : pO.coeff 0 = 0 :=
    odd_coeff_even_eq_zero hOodd (by simp)
  have hOX : pO = Polynomial.X * pO.divX := by
    have hXd := Polynomial.X_mul_divX_add pO
    rw [hO0] at hXd
    simpa using hXd.symm
  have hdivX_even : (pO.divX).comp (-Polynomial.X) = pO.divX := by
    ext n
    rw [coeff_comp_neg_X, Polynomial.coeff_divX]
    rcases Nat.even_or_odd n with he' | ho'
    · rw [he'.neg_one_pow, one_mul]
    · rw [odd_coeff_even_eq_zero hOodd ho'.add_one]
      ring
  obtain ⟨po, hpo⟩ := exists_comp_sq_of_comp_neg_eq_self _ hdivX_even
  refine ⟨pe, po, ?_, ?_, ?_⟩
  · rw [hsplit, hpe, hOX, hpo]
  · by_cases hpe0 : pe = 0
    · rw [hpe0]
      simp
    · have : pE.natDegree = 2 * pe.natDegree := by
        rw [hpe, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
        ring
      omega
  · intro hpo0
    have hdivX0 : pO.divX ≠ 0 := by
      rw [hpo]
      intro hcontra
      apply hpo0
      have hc : Polynomial.contract 2 (po.comp (Polynomial.X ^ 2))
          = Polynomial.contract 2 0 := by rw [hcontra]
      rw [← Polynomial.expand_eq_comp_X_pow,
        Polynomial.contract_expand 2 two_ne_zero] at hc
      rw [show Polynomial.contract 2 (0 : Polynomial ℝ) = 0 from by
        ext n
        rw [Polynomial.coeff_contract two_ne_zero]
        simp] at hc
      exact hc
    have h1 : pO.natDegree = 1 + pO.divX.natDegree := by
      conv_lhs => rw [hOX]
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hdivX0,
        Polynomial.natDegree_X]
    have h2 : pO.divX.natDegree = 2 * po.natDegree := by
      rw [hpo, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
      ring
    omega

/-- The norm polynomial `N` of a nonzero real polynomial `hp`:
`N(s²) = |hp(i·s)|²`, `N` is nonnegative on `[0,∞)`, nonzero, of degree at
most `deg hp`.  (Paper `N_h`, Lemma 4.2.) -/
theorem exists_norm_poly (hp : Polynomial ℝ) (hhp : hp ≠ 0) :
    ∃ N : Polynomial ℝ, N ≠ 0 ∧ N.natDegree ≤ hp.natDegree ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ N.eval t) ∧
      (∀ s : ℝ, N.eval (s ^ 2)
        = Complex.normSq (evalC (Complex.I * (s : ℂ)) hp)) := by
  obtain ⟨pe, po, hdecomp, hEdeg, hOdeg⟩ := exists_even_odd_split hp
  set N : Polynomial ℝ := (pe.comp (-Polynomial.X)) ^ 2
    + Polynomial.X * (po.comp (-Polynomial.X)) ^ 2 with hN
  have hval : ∀ s : ℝ, N.eval (s ^ 2)
      = Complex.normSq (evalC (Complex.I * (s : ℂ)) hp) := by
    intro s
    have hsq : (Complex.I * (s : ℂ)) ^ 2 = ((-(s ^ 2) : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]
      push_cast
      ring
    have hz : evalC (Complex.I * (s : ℂ)) hp
        = ((pe.eval (-(s ^ 2)) : ℝ) : ℂ)
          + Complex.I * (s : ℂ) * ((po.eval (-(s ^ 2)) : ℝ) : ℂ) := by
      rw [hdecomp, evalC_add, evalC_mul, evalC_comp_X_sq, evalC_comp_X_sq,
        evalC_X, hsq, evalC_ofReal, evalC_ofReal]
    rw [hz]
    rw [Complex.normSq_apply]
    have hre : (((pe.eval (-(s ^ 2)) : ℝ) : ℂ)
        + Complex.I * (s : ℂ) * ((po.eval (-(s ^ 2)) : ℝ) : ℂ)).re
        = pe.eval (-(s ^ 2)) := by
      simp
    have him : (((pe.eval (-(s ^ 2)) : ℝ) : ℂ)
        + Complex.I * (s : ℂ) * ((po.eval (-(s ^ 2)) : ℝ) : ℂ)).im
        = s * po.eval (-(s ^ 2)) := by
      simp
    rw [hre, him, hN]
    simp [Polynomial.eval_comp]
    ring
  refine ⟨N, ?_, ?_, ?_, hval⟩
  · intro hN0
    apply hhp
    apply eq_zero_of_forall_evalC_I_mul
    intro s
    have := hval s
    rw [hN0] at this
    simp at this
    exact Complex.normSq_eq_zero.mp this.symm
  · have hpe2 : ((pe.comp (-Polynomial.X)) ^ 2).natDegree ≤ hp.natDegree := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_comp,
        Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
      omega
    have hpo2 : (Polynomial.X * (po.comp (-Polynomial.X)) ^ 2).natDegree
        ≤ hp.natDegree := by
      by_cases hpo0 : po = 0
      · rw [hpo0]
        simp
      · have hcompne : po.comp (-Polynomial.X) ≠ 0 := by
          intro hc
          apply hpo0
          have hcc : (po.comp (-Polynomial.X)).comp (-Polynomial.X)
              = (0 : Polynomial ℝ).comp (-Polynomial.X) := by rw [hc]
          rw [comp_neg_X_comp_neg_X] at hcc
          simpa using hcc
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero
          (pow_ne_zero 2 hcompne), Polynomial.natDegree_X,
          Polynomial.natDegree_pow, Polynomial.natDegree_comp,
          Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
        have := hOdeg hpo0
        omega
    rw [hN]
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le hpe2 hpo2)
  · intro t ht
    rw [hN]
    simp [Polynomial.eval_comp]
    positivity

/-- **Kernel data extraction** (paper Lemmas 4.1–4.2 packaged): an
independent pair whose resonant values all vanish factors through the
half-turn kernel, with coprime independent quotients, the degree budget,
and the norm polynomial `N` of the common factor. -/
theorem kernel_data {d : ℕ} (x y : Fin d → ℝ)
    (hlin : LinearIndependent ℝ ![polyVec x, polyVec y])
    (hres : ∀ s : ℝ, resVal x y s = 0) :
    ∃ (hp E F N : Polynomial ℝ),
      polyVec x = hp * E.comp (Polynomial.X ^ 2) ∧
      polyVec y = hp * F.comp (Polynomial.X ^ 2) ∧
      IsCoprime E F ∧ LinearIndependent ℝ ![E, F] ∧
      hp.natDegree + 2 * max E.natDegree F.natDegree ≤ d - 1 ∧
      N ≠ 0 ∧ N.natDegree ≤ hp.natDegree ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ N.eval t) ∧
      (∀ s : ℝ, N.eval (s ^ 2)
        = Complex.normSq (evalC (Complex.I * (s : ℂ)) hp)) := by
  have hU0 : polyVec x ≠ 0 := by
    intro h0
    have := hlin.ne_zero 0
    simp only [Matrix.cons_val_zero] at this
    exact this h0
  have hV0 : polyVec y ≠ 0 := by
    intro h0
    have := hlin.ne_zero 1
    simp only [Matrix.cons_val_one, Matrix.head_cons] at this
    exact this h0
  obtain ⟨hp, E, F, hUeq, hVeq, hcop⟩ :=
    halfTurn_kernel _ _ (halfTurn_of_resVal_zero x y hres)
  have hhp0 : hp ≠ 0 := fun h0 => hU0 (by rw [hUeq, h0, zero_mul])
  have hEc0 : E.comp (Polynomial.X ^ 2) ≠ 0 :=
    fun h0 => hU0 (by rw [hUeq, h0, mul_zero])
  have hFc0 : F.comp (Polynomial.X ^ 2) ≠ 0 :=
    fun h0 => hV0 (by rw [hVeq, h0, mul_zero])
  have hF0 : F ≠ 0 := by
    intro h0
    apply hFc0
    rw [h0]
    simp
  have hlinEF : LinearIndependent ℝ ![E, F] := by
    rw [linearIndependent_fin2]
    constructor
    · simpa using hF0
    · intro a haE
      simp only [Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero] at haE
      have hUV : polyVec x = a • polyVec y := by
        rw [hUeq, hVeq, ← haE, Polynomial.smul_comp, mul_smul_comm]
      have := (linearIndependent_fin2.mp hlin).2 a
      simp only [Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero] at this
      exact this hUV.symm
  have hdegU : hp.natDegree + 2 * E.natDegree ≤ d - 1 := by
    have hmul : (polyVec x).natDegree
        = hp.natDegree + (E.comp (Polynomial.X ^ 2)).natDegree := by
      rw [hUeq, Polynomial.natDegree_mul hhp0 hEc0]
    have hcompdeg : (E.comp (Polynomial.X ^ 2)).natDegree = 2 * E.natDegree := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
      ring
    have := polyVec_natDegree_le x
    omega
  have hdegV : hp.natDegree + 2 * F.natDegree ≤ d - 1 := by
    have hmul : (polyVec y).natDegree
        = hp.natDegree + (F.comp (Polynomial.X ^ 2)).natDegree := by
      rw [hVeq, Polynomial.natDegree_mul hhp0 hFc0]
    have hcompdeg : (F.comp (Polynomial.X ^ 2)).natDegree = 2 * F.natDegree := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
      ring
    have := polyVec_natDegree_le y
    omega
  obtain ⟨N, hN0, hNdeg, hNnn, hNval⟩ := exists_norm_poly hp hhp0
  refine ⟨hp, E, F, N, hUeq, hVeq, hcop, hlinEF, ?_, hN0, hNdeg, hNnn, hNval⟩
  rcases max_cases E.natDegree F.natDegree with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;>
    omega

end

end PhaseRetrieval
