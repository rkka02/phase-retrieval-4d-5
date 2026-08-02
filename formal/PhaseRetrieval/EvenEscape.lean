/-
Even resonance escape — the algebraic core (paper `thm:evenescape`, Steps 4–5,
plus the pair-summation Step 4), fully formalized.

Paper decomposition (008/review4 restructuring):
  Steps 0–3 (compactness, uniform Taylor expansion, Vandermonde inverse,
  passage to the limit, and the resonant-kernel factorization of
  Lemmas 4.1–4.2) form the *analytic extraction*: from "no small rotation
  separates" they extract a jet-relation data package.  That extraction is
  the declared analytic input `ax_escape_extraction` (Classification.lean) —
  a project-internal statement, NOT a classical theorem, and not the paper's
  Theorem 4.3 itself.
  Steps 4–5 — the pair summation, the even-multiplicity count for the
  nonnegative factor, the Wronskian degree budget, and the parity case
  split — are proved here as `escape_algebraic`.  This is exactly the part
  of the proof where external review (008/review2) had found a b-parity gap
  in an earlier prose version; it is now machine-checked.

No axioms are used in this file.
-/
import PhaseRetrieval.Defs

open Polynomial

namespace PhaseRetrieval

/-! ### The rotating-line points and the concrete escape pattern -/

/-- The unit-circle point `ζ_c = c + i√(1−c²)`. For `|c| < 1` its imaginary
part is positive. (paper §4, `ζ_c`) -/
noncomputable def zeta (c : ℝ) : ℂ := ⟨c, Real.sqrt (1 - c ^ 2)⟩

@[simp] theorem zeta_re (c : ℝ) : (zeta c).re = c := rfl

@[simp] theorem zeta_im (c : ℝ) : (zeta c).im = Real.sqrt (1 - c ^ 2) := rfl

theorem zeta_im_pos {c : ℝ} (hc : |c| < 1) : 0 < (zeta c).im := by
  have h1 : c ^ 2 < 1 := by nlinarith [sq_abs c, abs_nonneg c]
  exact Real.sqrt_pos.2 (by linarith)

/-- The concrete escape pattern for even `d` (paper eq. `eq:pattern` with the
hole pair `{d−2, d−1}`): the `d−1` negative values `−1, …, −(d−1)` followed by
the `d−3` positive values `1, …, d−3`.  Every absolute value `1, …, d−1`
occurs; the values `1, …, d−3` occur in `±` pairs. -/
noncomputable def escapePattern (d : ℕ) : Fin (2 * (d - 1) - 2) → ℝ := fun j =>
  if (j : ℕ) < d - 1 then -((j : ℕ) + 1 : ℝ) else ((j : ℕ) - (d - 1) + 1 : ℕ)

theorem escapePattern_ne_zero (d : ℕ) (j : Fin (2 * (d - 1) - 2)) :
    escapePattern d j ≠ 0 := by
  unfold escapePattern
  split
  · intro h
    have h' : ((j : ℕ) + 1 : ℝ) = 0 := by linarith [neg_eq_zero.mp h]
    have : ((j : ℕ) + 1 : ℕ) = 0 := by exact_mod_cast h'
    omega
  · intro h
    have : ((j : ℕ) - (d - 1) + 1 : ℕ) = 0 := by exact_mod_cast h
    omega

theorem escapePattern_injective (d : ℕ) :
    Function.Injective (escapePattern d) := by
  intro a b hab
  unfold escapePattern at hab
  apply Fin.ext
  split_ifs at hab with ha hb hb
  · have h' : ((a : ℕ) + 1 : ℝ) = ((b : ℕ) + 1 : ℝ) := by linarith
    have : ((a : ℕ) + 1 : ℕ) = ((b : ℕ) + 1 : ℕ) := by exact_mod_cast h'
    omega
  · exfalso
    have hpos : (0 : ℝ) < ((a : ℕ) + 1 : ℝ) := by positivity
    have hge : (0 : ℝ) ≤ (((b : ℕ) - (d - 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · exfalso
    have hpos : (0 : ℝ) < ((b : ℕ) + 1 : ℝ) := by positivity
    have hge : (0 : ℝ) ≤ (((a : ℕ) - (d - 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · have : ((a : ℕ) - (d - 1) + 1 : ℕ) = ((b : ℕ) - (d - 1) + 1 : ℕ) := by
      exact_mod_cast hab
    omega

/-! ### The rotated points satisfy the separator side conditions -/

theorem escapePoint_im_ne_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (d : ℕ) (j : Fin (2 * (d - 1) - 2)) :
    ((zeta c) * (escapePattern d j : ℂ)).im ≠ 0 := by
  have him : ((zeta c) * (escapePattern d j : ℂ)).im
      = (zeta c).im * escapePattern d j := by
    simp [Complex.mul_im]
  rw [him]
  have h1 : 0 < (zeta c).im := zeta_im_pos (by rw [abs_of_pos hc0]; exact hc1)
  exact mul_ne_zero (ne_of_gt h1) (escapePattern_ne_zero d j)

theorem escapePoint_distinct {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (d : ℕ) {j k : Fin (2 * (d - 1) - 2)} (hjk : j ≠ k) :
    (zeta c) * (escapePattern d j : ℂ) ≠ (zeta c) * (escapePattern d k : ℂ) ∧
    (zeta c) * (escapePattern d j : ℂ)
      ≠ starRingEnd ℂ ((zeta c) * (escapePattern d k : ℂ)) := by
  have hzim : 0 < (zeta c).im := zeta_im_pos (by rw [abs_of_pos hc0]; exact hc1)
  have hzne : zeta c ≠ 0 := by
    intro h0
    rw [h0] at hzim
    simp at hzim
  constructor
  · intro heq
    have := mul_left_cancel₀ hzne heq
    exact hjk (escapePattern_injective d (by exact_mod_cast this))
  · intro heq
    have hconj : starRingEnd ℂ ((zeta c) * (escapePattern d k : ℂ))
        = (starRingEnd ℂ (zeta c)) * (escapePattern d k : ℂ) := by
      rw [map_mul, Complex.conj_ofReal]
    rw [hconj] at heq
    have him : (zeta c).im * escapePattern d j
        = -(zeta c).im * escapePattern d k := by
      have := congrArg Complex.im heq
      simpa [Complex.mul_im] using this
    have hre : c * escapePattern d j = c * escapePattern d k := by
      have := congrArg Complex.re heq
      simpa [Complex.mul_re] using this
    have hrr : escapePattern d j = escapePattern d k :=
      mul_left_cancel₀ (ne_of_gt hc0) hre
    rw [hrr] at him
    have : escapePattern d k = 0 := by
      have h2 : (2 : ℝ) * (zeta c).im * escapePattern d k = 0 := by linarith
      have := mul_eq_zero.1 h2
      rcases this with h | h
      · exact absurd h (by positivity)
      · exact h
    exact escapePattern_ne_zero d k this

/-! ### Wronskian degree budget (paper Step 5: `deg G ≤ 2k−2`) -/

private lemma natDegree_le_pred_of_coeff_top_eq_zero {P : Polynomial ℝ} {k : ℕ}
    (hP : P.natDegree ≤ k) (h0 : P.coeff k = 0) : P.natDegree ≤ k - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hmk | hmk
  · rcases Nat.eq_or_lt_of_le hP with _ | _
    · by_cases hmk' : m = k
      · rwa [hmk']
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma wronskian_smul_left (c : ℝ) (P Q : Polynomial ℝ) :
    wronskian (c • P) Q = c • wronskian P Q := by
  simp only [wronskian, Polynomial.derivative_smul, smul_mul_assoc, smul_sub]

/-- If both polynomials have `natDegree ≤ k`, their Wronskian has
`natDegree ≤ 2k−2`: the top coefficients of `EF′` and `E′F` cancel.
(paper Step 5, the equal-degree cancellation.) -/
theorem natDegree_wronskian_le {k : ℕ} {E F : Polynomial ℝ}
    (hE : E.natDegree ≤ k) (hF : F.natDegree ≤ k) :
    (wronskian E F).natDegree ≤ 2 * k - 2 := by
  rcases eq_or_ne (wronskian E F) 0 with hW | hW
  · simp [hW]
  by_cases hFk : F.coeff k = 0
  · have hF' : F.natDegree ≤ k - 1 := natDegree_le_pred_of_coeff_top_eq_zero hF hFk
    have hlt := Polynomial.natDegree_wronskian_lt_add hW
    omega
  by_cases hEk : E.coeff k = 0
  · have hE' : E.natDegree ≤ k - 1 := natDegree_le_pred_of_coeff_top_eq_zero hE hEk
    have hlt := Polynomial.natDegree_wronskian_lt_add hW
    omega
  · set c : ℝ := E.coeff k / F.coeff k with hc
    have hcancel : (E - c • F).coeff k = 0 := by
      simp only [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul, hc]
      field_simp
      ring
    have hdegsub : (E - c • F).natDegree ≤ k - 1 := by
      refine natDegree_le_pred_of_coeff_top_eq_zero ?_ hcancel
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      refine max_le hE (le_trans (Polynomial.natDegree_smul_le _ _) hF)
    have hWeq : wronskian E F = wronskian (E - c • F) F := by
      have hself : wronskian (c • F) F = 0 := by
        rw [wronskian_smul_left, wronskian_self_eq_zero, smul_zero]
      have hsplit := wronskian_add_left (E - c • F) (c • F) F
      rw [sub_add_cancel] at hsplit
      rw [hsplit, hself, add_zero]
    rw [hWeq] at hW ⊢
    have hlt := Polynomial.natDegree_wronskian_lt_add hW
    have hdF : F.natDegree ≤ k := hF
    omega

/-! ### Even multiplicity at positive roots of a nonnegative polynomial
(paper Step 5: `2e ≤ b`) -/

/-- A polynomial that is nonnegative on `[0, ∞)` has root multiplicity at
least `2` at every positive root: a simple root would force a sign change
inside the half-line. -/
theorem two_le_rootMultiplicity_of_nonneg {N : Polynomial ℝ} (hN : N ≠ 0)
    {r : ℝ} (hr : 0 < r) (hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ N.eval x)
    (hroot : N.eval r = 0) : 2 ≤ N.rootMultiplicity r := by
  by_contra hlt
  push_neg at hlt
  have h1 : 1 ≤ N.rootMultiplicity r :=
    (Polynomial.rootMultiplicity_pos hN).2 hroot
  have hm1 : N.rootMultiplicity r = 1 := by omega
  obtain ⟨q, hfac, hndvd⟩ :=
    N.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hN r
  rw [hm1, pow_one] at hfac
  have hqr : q.eval r ≠ 0 := by
    intro h0
    exact hndvd (Polynomial.dvd_iff_isRoot.2 h0)
  -- q keeps its sign on an open interval around r
  have hcont : Continuous fun x : ℝ => q.eval x := q.continuous
  rcases lt_or_gt_of_ne hqr with hneg | hpos
  · -- q(r) < 0 : just to the right of r, N = (x−r)·q < 0
    have hopen : IsOpen {x : ℝ | q.eval x < 0} :=
      isOpen_lt (by continuity) continuous_const
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen r hneg
    set x := r + ε / 2 with hx
    have hxball : x ∈ Metric.ball r ε := by
      rw [Metric.mem_ball, Real.dist_eq, hx,
        show r + ε / 2 - r = ε / 2 by ring, abs_of_pos (by linarith)]
      linarith
    have hqx : q.eval x < 0 := hball hxball
    have hNx : N.eval x < 0 := by
      rw [hfac]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      have : 0 < x - r := by simp [hx]; linarith
      nlinarith
    have := hnn x (by simp [hx]; linarith)
    linarith
  · -- q(r) > 0 : just to the left of r (still positive), N = (x−r)·q < 0
    have hopen : IsOpen {x : ℝ | 0 < q.eval x} :=
      isOpen_lt continuous_const (by continuity)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen r hpos
    set δ := min (ε / 2) (r / 2) with hδ
    have hδpos : 0 < δ := by
      simp [hδ]
      constructor <;> linarith
    set x := r - δ with hx
    have hxball : x ∈ Metric.ball r ε := by
      simp only [hx, Metric.mem_ball, Real.dist_eq]
      rw [abs_of_nonpos (by linarith)]
      have : δ ≤ ε / 2 := min_le_left _ _
      linarith
    have hqx : 0 < q.eval x := hball hxball
    have hxpos : 0 < x := by
      have : δ ≤ r / 2 := min_le_right _ _
      simp only [hx]
      linarith
    have hNx : N.eval x < 0 := by
      rw [hfac]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      have : x - r < 0 := by simp [hx]; linarith
      nlinarith
    have := hnn x (le_of_lt hxpos)
    linarith

/-- Distinct roots of multiplicity `≥ 2` cost `2` degrees each. -/
theorem two_mul_card_le_natDegree {N : Polynomial ℝ} (hN : N ≠ 0)
    (T : Finset ℝ) (hT : ∀ r ∈ T, 2 ≤ N.rootMultiplicity r) :
    2 * T.card ≤ N.natDegree := by
  classical
  have hsub : T ⊆ N.roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots']
    refine ⟨hN, ?_⟩
    have h2 := hT r hr
    have := (Polynomial.rootMultiplicity_pos hN (x := r))
    exact this.1 (by omega)
  have hcount : ∀ r ∈ T, 2 ≤ N.roots.count r := by
    intro r hr
    rw [Polynomial.count_roots]
    exact hT r hr
  calc 2 * T.card = ∑ _r ∈ T, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ r ∈ T, N.roots.count r := Finset.sum_le_sum hcount
    _ ≤ ∑ r ∈ N.roots.toFinset, N.roots.count r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => Nat.zero_le _)
    _ = Multiset.card N.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ N.natDegree := N.card_roots'

/-! ### Constants are dependent -/

private lemma not_linearIndependent_C (a b : ℝ) :
    ¬ LinearIndependent ℝ ![Polynomial.C a, Polynomial.C b] := by
  rw [linearIndependent_fin2]
  push_neg
  intro hb
  have hbne : b ≠ 0 := by
    intro h0
    apply hb
    simp [Matrix.cons_val_one, h0]
  refine ⟨a / b, ?_⟩
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
  rw [Polynomial.smul_C, smul_eq_mul]
  congr 1
  field_simp

/-! ### The algebraic core of the escape (paper Steps 4–5) -/

/-- **Paper Theorem 4.3, Steps 4–5, formalized.**  Given the data package
produced by the analytic extraction (paper Steps 0–3 and Lemmas 4.1–4.2):
a budget `b + 2k ≤ d−1`, a nonzero polynomial `N` of degree `≤ b`
nonnegative on `[0,∞)` (this is `N_h`), coprime independent `E, F` of degree
`≤ k`, a polynomial `R̃` of degree `≤ d−2`, and the first-jet relation at
the paired values `±1, …, ±(d−3)` — a contradiction follows.  The proof is
the pair summation (Step 4), the even-multiplicity count `2e ≤ b`, the
Wronskian budget `deg G ≤ 2k−2`, and the parity case split on `b` (Step 5;
the step repaired after 008/review2). -/
theorem escape_algebraic (d : ℕ) (hd : 4 ≤ d) (hev : Even d)
    (b k : ℕ) (N E F Rt : Polynomial ℝ)
    (hbk : b + 2 * k ≤ d - 1)
    (hNne : N ≠ 0) (hNdeg : N.natDegree ≤ b)
    (hNnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ N.eval x)
    (hE : E.natDegree ≤ k) (hF : F.natDegree ≤ k)
    (hcop : IsCoprime E F)
    (hlin : LinearIndependent ℝ ![E, F])
    (hRt : Rt.natDegree ≤ d - 2)
    (hjet : ∀ m : ℕ, 1 ≤ m → m ≤ d - 3 →
      ((m : ℝ) * Rt.eval ((m : ℝ) ^ 2)
          + 2 * (m : ℝ) ^ 2 * N.eval ((m : ℝ) ^ 2)
            * (wronskian E F).eval (-((m : ℝ) ^ 2)) = 0)
      ∧ ((-(m : ℝ)) * Rt.eval ((m : ℝ) ^ 2)
          + 2 * (m : ℝ) ^ 2 * N.eval ((m : ℝ) ^ 2)
            * (wronskian E F).eval (-((m : ℝ) ^ 2)) = 0)) :
    False := by
  classical
  set G : Polynomial ℝ := wronskian E F with hG
  -- Step 4: pair summation kills the odd term.
  have hprod : ∀ m : ℕ, 1 ≤ m → m ≤ d - 3 →
      N.eval ((m : ℝ) ^ 2) * G.eval (-((m : ℝ) ^ 2)) = 0 := by
    intro m hm1 hm2
    obtain ⟨hplus, hminus⟩ := hjet m hm1 hm2
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have ht : 2 * (m : ℝ) ^ 2 * N.eval ((m : ℝ) ^ 2)
        * G.eval (-((m : ℝ) ^ 2)) = 0 := by
      linarith [hplus, hminus]
    rcases mul_eq_zero.1 ht with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' (by positivity)
      · rw [h', zero_mul]
    · rw [h, mul_zero]
  -- If the Wronskian vanishes identically, E and F are constants — dependent.
  by_cases hGzero : G = 0
  · obtain ⟨hdE, hdF⟩ := hcop.wronskian_eq_zero_iff.1 hGzero
    have hEc : E = Polynomial.C (E.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.1 hdE)
    have hFc : F = Polynomial.C (F.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.1 hdF)
    rw [hEc, hFc] at hlin
    exact not_linearIndependent_C _ _ hlin
  -- Otherwise run the counting.
  · have hk1 : 1 ≤ k := by
      by_contra hk0
      push_neg at hk0
      interval_cases k
      have hE0 : E = Polynomial.C (E.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      have hF0 : F = Polynomial.C (F.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      apply hGzero
      rw [hG, hE0, hF0]
      simp [wronskian]
    letI : DecidablePred fun m : ℕ => N.eval ((m : ℝ) ^ 2) = 0 :=
      Classical.decPred _
    set P : Finset ℕ := Finset.Icc 1 (d - 3) with hP
    set P0 : Finset ℕ := P.filter (fun m => N.eval ((m : ℝ) ^ 2) = 0) with hP0
    set P1 : Finset ℕ := P.filter (fun m => ¬ N.eval ((m : ℝ) ^ 2) = 0) with hP1
    have hsplit : P0.card + P1.card = P.card :=
      Finset.filter_card_add_filter_neg_card_eq_card _
    have hPcard : P.card = d - 3 := by
      rw [hP, Nat.card_Icc]
      omega
    -- squares are injective on positive naturals
    have hsq_inj : ∀ x ∈ P, ∀ y ∈ P, ((x : ℝ) ^ 2 = (y : ℝ) ^ 2) → x = y := by
      intro x hx y hy hxy
      have hx1 : 1 ≤ x := (Finset.mem_Icc.1 hx).1
      have hy1 : 1 ≤ y := (Finset.mem_Icc.1 hy).1
      have hxpos : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg _
      have hypos : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg _
      have : (x : ℝ) = (y : ℝ) := by
        nlinarith [sq_nonneg ((x : ℝ) - (y : ℝ)), sq_nonneg ((x : ℝ) + (y : ℝ))]
      exact_mod_cast this
    -- 2·|P0| ≤ b : each square is a root of N of multiplicity ≥ 2
    have hcount0 : 2 * P0.card ≤ b := by
      have himg : (P0.image (fun m : ℕ => (m : ℝ) ^ 2)).card = P0.card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        exact hsq_inj x (Finset.mem_of_mem_filter _ hx)
          y (Finset.mem_of_mem_filter _ hy) hxy
      have hmult : ∀ r ∈ P0.image (fun m : ℕ => (m : ℝ) ^ 2),
          2 ≤ N.rootMultiplicity r := by
        intro r hr
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hr
        have hm1 : 1 ≤ m := (Finset.mem_Icc.1 (Finset.mem_of_mem_filter _ hm)).1
        have hroot : N.eval ((m : ℝ) ^ 2) = 0 := (Finset.mem_filter.1 hm).2
        refine two_le_rootMultiplicity_of_nonneg hNne ?_ hNnn hroot
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        nlinarith
      have := two_mul_card_le_natDegree hNne _ hmult
      rw [himg] at this
      omega
    -- |P1| ≤ 2k−2 : the negated squares are distinct roots of G
    have hcount1 : P1.card ≤ 2 * k - 2 := by
      have himg : (P1.image (fun m : ℕ => -((m : ℝ) ^ 2))).card = P1.card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        refine hsq_inj x (Finset.mem_of_mem_filter _ hx)
          y (Finset.mem_of_mem_filter _ hy) ?_
        linarith [neg_injective hxy]
      have hsubroots : P1.image (fun m : ℕ => -((m : ℝ) ^ 2)) ⊆
          G.roots.toFinset := by
        intro r hr
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨hmP, hmN⟩ := Finset.mem_filter.1 hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hmP).1
        have hm2 : m ≤ d - 3 := (Finset.mem_Icc.1 hmP).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots']
        refine ⟨hGzero, ?_⟩
        have := hprod m hm1 hm2
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hmN
        · exact h
      calc P1.card = (P1.image (fun m : ℕ => -((m : ℝ) ^ 2))).card := himg.symm
        _ ≤ G.roots.toFinset.card := Finset.card_le_card hsubroots
        _ ≤ Multiset.card G.roots := Multiset.toFinset_card_le _
        _ ≤ G.natDegree := G.card_roots'
        _ ≤ 2 * k - 2 := natDegree_wronskian_le hE hF
    -- Step 5 finale: parity contradiction.
    obtain ⟨D, hD⟩ := hev
    omega

end PhaseRetrieval
