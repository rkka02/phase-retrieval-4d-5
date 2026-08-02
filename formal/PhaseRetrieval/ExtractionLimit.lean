/-
The analytic completion of the even-resonance extraction (Campaign A, L7).

From failure of the separator property at every scale we already have (in
`FailureSequence`/`StiefelCompact`) a normalized failing sequence and a
convergent subsequence of orthonormal planes.  This module finishes the
extraction:

* the limit plane satisfies every resonant equation, so its correction
  polynomial `Rpoly` vanishes at the `d-1` interpolation nodes and hence
  identically (`resVal_limit_eq_zero_everywhere`);
* dividing the resonant values by the rotation angle `δ_n = π/2 − arccos c_n`
  and using the uniform first-order expansion `sinSum_first_order`, the
  rescaled coefficient vectors of `Rpoly` stay in a fixed compact box by the
  Lagrange bound, so a second subsequence converges to the coefficients of a
  limit polynomial `Rt`;
* in the limit, the divided equations become the exact first-jet relation
  `s·Rt(s²) = jetCoeff(x∞,y∞,s)` at every escape-pattern point.

The final theorem `escape_extraction` has, verbatim, the statement of the
former analytic trust point `ax_escape_extraction`.

No project-specific axioms are used in this file.
-/
import PhaseRetrieval.VandermondeBound
import PhaseRetrieval.ExtractionContinuity
import PhaseRetrieval.ExtractionAssembly

open Polynomial Filter
open scoped Topology

namespace PhaseRetrieval

noncomputable section

/-! ### Escape-pattern bookkeeping -/

/-- Every escape-pattern value is bounded by `d` in absolute value. -/
lemma abs_escapePattern_le (d : ℕ) (j : Fin (2 * (d - 1) - 2)) :
    |escapePattern d j| ≤ (d : ℝ) := by
  have hj := j.isLt
  unfold escapePattern
  split_ifs with h
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    have hle : (j : ℕ) + 1 ≤ d := by omega
    exact_mod_cast hle
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hle : (j : ℕ) - (d - 1) + 1 ≤ d := by omega
    exact_mod_cast hle

/-- The pattern contains the negative value `−(i+1)` for every `i < d−1`. -/
lemma escapePattern_neg_val (d : ℕ) (hd : 3 ≤ d) (i : Fin (d - 1)) :
    ∃ j : Fin (2 * (d - 1) - 2),
      escapePattern d j = -((((i : ℕ) + 1 : ℕ) : ℝ)) := by
  have hi := i.isLt
  refine ⟨⟨(i : ℕ), by omega⟩, ?_⟩
  unfold escapePattern
  rw [if_pos (by simpa using hi)]
  push_cast
  ring

/-- The pattern contains the positive value `m` for every `1 ≤ m ≤ d−3`. -/
lemma escapePattern_pos_val (d : ℕ) (hd : 4 ≤ d) (m : ℕ) (h1 : 1 ≤ m)
    (h3 : m ≤ d - 3) :
    ∃ j : Fin (2 * (d - 1) - 2), escapePattern d j = (m : ℝ) := by
  refine ⟨⟨d - 1 + (m - 1), by omega⟩, ?_⟩
  unfold escapePattern
  rw [if_neg (by simp)]
  have hval : (d - 1 + (m - 1)) - (d - 1) + 1 = m := by omega
  exact_mod_cast congrArg (fun t : ℕ => (t : ℝ)) hval

/-- The pattern contains the negative value `−m` for every `1 ≤ m ≤ d−3`. -/
lemma escapePattern_negm_val (d : ℕ) (hd : 4 ≤ d) (m : ℕ) (h1 : 1 ≤ m)
    (h3 : m ≤ d - 3) :
    ∃ j : Fin (2 * (d - 1) - 2), escapePattern d j = -(m : ℝ) := by
  obtain ⟨j, hj⟩ := escapePattern_neg_val d (by omega) ⟨m - 1, by omega⟩
  refine ⟨j, ?_⟩
  rw [hj]
  have hval : (m - 1) + 1 = m := by omega
  exact_mod_cast congrArg (fun t : ℕ => -((t : ℕ) : ℝ)) hval

/-! ### Consequences of membership in the orthonormal-pair set -/

/-- Left coordinates of an orthonormal pair are bounded by one. -/
lemma abs_coeffPairLeft_le_one {d : ℕ} {p : CoeffPair d}
    (hp : p ∈ orthonormalPairSet d) (i : Fin d) :
    |coeffPairLeft p i| ≤ 1 := by
  have h1 : ‖p.1‖ = 1 := hp.1
  have hc := PiLp.norm_apply_le p.1 i
  rw [h1] at hc
  simpa [coeffPairLeft, Real.norm_eq_abs] using hc

/-- Right coordinates of an orthonormal pair are bounded by one. -/
lemma abs_coeffPairRight_le_one {d : ℕ} {p : CoeffPair d}
    (hp : p ∈ orthonormalPairSet d) (i : Fin d) :
    |coeffPairRight p i| ≤ 1 := by
  have h2 : ‖p.2‖ = 1 := hp.2.1
  have hc := PiLp.norm_apply_le p.2 i
  rw [h2] at hc
  simpa [coeffPairRight, Real.norm_eq_abs] using hc

/-- The coefficient polynomials of an orthonormal pair are linearly
independent. -/
lemma polyVec_pair_linearIndependent_of_mem {d : ℕ} {p : CoeffPair d}
    (hp : p ∈ orthonormalPairSet d) :
    LinearIndependent ℝ
      ![polyVec (coeffPairLeft p), polyVec (coeffPairRight p)] := by
  obtain ⟨h1, h2, h0⟩ := hp
  have horth : Orthonormal ℝ ![p.1, p.2] := by
    constructor
    · intro i
      fin_cases i <;> simpa [h1, h2]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa using h0
      · simpa [real_inner_comm] using h0
      · exact absurd rfl hij
  have hlin := horth.linearIndependent
  have hraw := hlin.map'
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
    (LinearMap.ker_eq_bot.mpr
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).injective)
  have hpoly := hraw.map' (polyVecLinear d)
    (LinearMap.ker_eq_bot.mpr (polyVecLinear_injective d))
  have hfam :
      (⇑(polyVecLinear d) ∘
        ⇑(WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap ∘ ![p.1, p.2])
      = ![polyVec (coeffPairLeft p), polyVec (coeffPairRight p)] := by
    funext i
    fin_cases i <;> rfl
  rwa [hfam] at hpoly

/-! ### The limit plane satisfies every resonant equation -/

/-- If the rotating secant equations hold along the convergent sequence at
every pattern point, the limit plane's resonant value vanishes identically:
the correction polynomial vanishes at the `d−1` nodes, hence is zero. -/
theorem resVal_limit_eq_zero_everywhere {d : ℕ} (hd : 4 ≤ d)
    {c : ℕ → ℝ} {q : ℕ → CoeffPair d} {p : CoeffPair d}
    (hc : Tendsto c atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 p))
    (hzero : ∀ n, ∀ j : Fin (2 * (d - 1) - 2),
      rotatedDeltaCoeff (escapePattern d j) (c n, q n) = 0) :
    ∀ s : ℝ, resVal (coeffPairLeft p) (coeffPairRight p) s = 0 := by
  have hnode : ∀ i : Fin (d - 1),
      (Rpoly (coeffPairLeft p) (coeffPairRight p)).eval (squareNode d i)
        = 0 := by
    intro i
    obtain ⟨j, hj⟩ := escapePattern_neg_val d (by omega) i
    have h0 : resVal (coeffPairLeft p) (coeffPairRight p)
        (escapePattern d j) = 0 :=
      resVal_eq_zero_of_rotated_limit (escapePattern d j) hc hq
        (fun n => hzero n j)
    rw [hj, resVal_eq_mul] at h0
    have hne : -((((i : ℕ) + 1 : ℕ) : ℝ)) ≠ 0 := by
      simp only [ne_eq, neg_eq_zero]
      exact_mod_cast Nat.succ_ne_zero (i : ℕ)
    have hsq : (-((((i : ℕ) + 1 : ℕ) : ℝ))) ^ 2 = squareNode d i := by
      rw [neg_sq]
      rfl
    rw [hsq] at h0
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hR0 : Rpoly (coeffPairLeft p) (coeffPairRight p) = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (squareNode_injective d) hnode
    rw [Fintype.card_fin]
    have := Rpoly_natDegree_le (by omega : 1 ≤ d)
      (coeffPairLeft p) (coeffPairRight p)
    omega
  intro s
  rw [resVal_eq_mul, hR0]
  simp

/-! ### Continuity and a crude uniform bound for the first jet -/

/-- The first-jet coefficient is jointly continuous in the coefficient
pair, at every fixed sample point. -/
theorem continuous_jetPair {d : ℕ} (s : ℝ) :
    Continuous (fun q : CoeffPair d =>
      jetCoeff (coeffPairLeft q) (coeffPairRight q) s) := by
  unfold jetCoeff
  apply continuous_finsetSum
  intro k _
  apply continuous_finsetSum
  intro l _
  have hk : Continuous (fun q : CoeffPair d => coeffPairLeft q k) := by
    unfold coeffPairLeft
    fun_prop
  have hl : Continuous (fun q : CoeffPair d => coeffPairRight q l) := by
    unfold coeffPairRight
    fun_prop
  exact ((hk.mul hl).mul continuous_const).mul continuous_const

/-- Crude uniform bound: on the coordinate box `|x|,|y| ≤ 1` and samples
`|s| ≤ d`, the first jet is bounded by `d^(2d+1)`. -/
theorem abs_jetCoeff_le {d : ℕ} (hd : 1 ≤ d) (x y : Fin d → ℝ)
    (hx : ∀ k, |x k| ≤ 1) (hy : ∀ l, |y l| ≤ 1) {s : ℝ}
    (hs : |s| ≤ (d : ℝ)) :
    |jetCoeff x y s| ≤ (d : ℝ) ^ (2 * d + 1) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hterm : ∀ k l : Fin d,
      |x k * y l * s ^ ((k : ℕ) + (l : ℕ))
        * ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))
            * Real.cos ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / 2)))|
      ≤ (d : ℝ) ^ (2 * d - 1) := by
    intro k l
    rw [abs_mul, abs_mul, abs_mul]
    have hxk : |x k| ≤ 1 := hx k
    have hyl : |y l| ≤ 1 := hy l
    have hpow : |s ^ ((k : ℕ) + (l : ℕ))| ≤ (d : ℝ) ^ (2 * d - 2) := by
      rw [abs_pow]
      calc |s| ^ ((k : ℕ) + (l : ℕ))
          ≤ (d : ℝ) ^ ((k : ℕ) + (l : ℕ)) :=
            pow_le_pow_left₀ (abs_nonneg s) hs _
        _ ≤ (d : ℝ) ^ (2 * d - 2) := by
            apply pow_le_pow_right₀ hd1
            have := k.isLt
            have := l.isLt
            omega
    have hfreq : |(((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))
        * Real.cos ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / 2))|
        ≤ (d : ℝ) := by
      rw [abs_mul]
      calc |(((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))|
            * |Real.cos ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / 2))|
          ≤ (d : ℝ) * 1 := by
            apply mul_le_mul _ (Real.abs_cos_le_one _) (abs_nonneg _)
              (by positivity)
            rw [abs_sub_le_iff]
            constructor
            · have hk := k.isLt
              have : ((k : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt hk
              have hl0 : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := Nat.cast_nonneg _
              linarith
            · have hl := l.isLt
              have : ((l : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt hl
              have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
              linarith
        _ = (d : ℝ) := mul_one _
    calc |x k| * |y l| * |s ^ ((k : ℕ) + (l : ℕ))|
        * |(((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))
            * Real.cos ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / 2))|
        ≤ 1 * 1 * (d : ℝ) ^ (2 * d - 2) * (d : ℝ) := by
          apply mul_le_mul _ hfreq (abs_nonneg _) (by positivity)
          apply mul_le_mul _ hpow (abs_nonneg _) (by positivity)
          exact mul_le_mul hxk hyl (abs_nonneg _) (by linarith)
      _ = (d : ℝ) ^ (2 * d - 1) := by
          rw [one_mul, one_mul, ← pow_succ]
          congr 1
          omega
  calc |jetCoeff x y s|
      ≤ ∑ k : Fin d, |∑ l : Fin d,
          x k * y l * s ^ ((k : ℕ) + (l : ℕ))
            * ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))
                * Real.cos ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))
                    * (Real.pi / 2)))| := by
        unfold jetCoeff
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d, ∑ _l : Fin d, (d : ℝ) ^ (2 * d - 1) := by
        apply Finset.sum_le_sum
        intro k _
        calc |∑ l : Fin d, x k * y l * s ^ ((k : ℕ) + (l : ℕ))
              * ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))
                  * Real.cos ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))
                      * (Real.pi / 2)))|
            ≤ ∑ l : Fin d, |x k * y l * s ^ ((k : ℕ) + (l : ℕ))
              * ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))
                  * Real.cos ((((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))
                      * (Real.pi / 2)))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _l : Fin d, (d : ℝ) ^ (2 * d - 1) :=
              Finset.sum_le_sum fun l _ => hterm k l
    _ = (d : ℝ) ^ 2 * (d : ℝ) ^ (2 * d - 1) := by
        simp [Finset.sum_const, mul_comm]
        ring
    _ = (d : ℝ) ^ (2 * d + 1) := by
        rw [← pow_add]
        congr 1
        omega


/-! ### Bridges between the pair-point and the datum coordinates -/

/-- Left coordinates of the chosen failure pair point are the normalized
datum coordinates. -/
lemma coeffPairLeft_failurePairPoint (d : ℕ) (hd : 4 ≤ d)
    (hfail : EscapeFailureHypothesis d) (n : ℕ) :
    coeffPairLeft (failurePairPoint d hd hfail n)
      = normalizedCoeff (failureDatumSeq d hd hfail n).x
          (failureDatumSeq d hd hfail n).y 0 := rfl

/-- Right coordinates of the chosen failure pair point are the normalized
datum coordinates. -/
lemma coeffPairRight_failurePairPoint (d : ℕ) (hd : 4 ≤ d)
    (hfail : EscapeFailureHypothesis d) (n : ℕ) :
    coeffPairRight (failurePairPoint d hd hfail n)
      = normalizedCoeff (failureDatumSeq d hd hfail n).x
          (failureDatumSeq d hd hfail n).y 1 := rfl

/-! ### The second extraction and the analytic endpoint -/

/-- **The analytic extraction, proved** (Campaign A, L7–L8; former
`ax_escape_extraction`, statement verbatim).  From failure at every scale:
the normalized failing planes have a convergent subsequence; the limit plane
satisfies every resonant equation and factors through the half-turn kernel
(`kernel_data`); dividing the equations by the rotation angle and using the
uniform first-order expansion, the Lagrange bound places the rescaled
correction coefficients in a fixed compact box, so a second subsequence
converges; the limit of the divided equations is the exact first-jet
relation at every escape-pattern point, which yields the data package. -/
theorem escape_extraction (d : ℕ) (hd : 4 ≤ d) (_hev : Even d)
    (hfail : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ c < ε ∧ c < 1 ∧
      ∃ U V : Polynomial ℝ, U.natDegree ≤ d - 1 ∧ V.natDegree ≤ d - 1 ∧
        LinearIndependent ℝ ![U, V] ∧
        ∀ j, Delta ((zeta c) * (escapePattern d j : ℂ)) U V = 0) :
    ∃ (b k : ℕ) (N E F Rt : Polynomial ℝ),
      b + 2 * k ≤ d - 1 ∧ N ≠ 0 ∧ N.natDegree ≤ b ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ N.eval x) ∧
      E.natDegree ≤ k ∧ F.natDegree ≤ k ∧ IsCoprime E F ∧
      LinearIndependent ℝ ![E, F] ∧ Rt.natDegree ≤ d - 2 ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ d - 3 →
        ((m : ℝ) * Rt.eval ((m : ℝ) ^ 2)
            + 2 * (m : ℝ) ^ 2 * N.eval ((m : ℝ) ^ 2)
              * (Polynomial.wronskian E F).eval (-((m : ℝ) ^ 2)) = 0)
        ∧ ((-(m : ℝ)) * Rt.eval ((m : ℝ) ^ 2)
            + 2 * (m : ℝ) ^ 2 * N.eval ((m : ℝ) ^ 2)
              * (Polynomial.wronskian E F).eval (-((m : ℝ) ^ 2)) = 0) := by
  classical
  have hfail' : EscapeFailureHypothesis d := hfail
  obtain ⟨p, hpmem, φ, hφ, hφtend⟩ := failurePair_tendsto_subseq d hd hfail'
  set cs : ℕ → ℝ := fun n => (failureDatumSeq d hd hfail' (φ n)).c with hcs
  set qs : ℕ → CoeffPair d := fun n =>
    failurePairPoint d hd hfail' (φ n) with hqs
  have hqtend : Tendsto qs atTop (𝓝 p) := by
    simp only [hqs]
    exact hφtend
  have hctend : Tendsto cs atTop (𝓝 0) := by
    simp only [hcs]
    exact (failureDatumSeq_c_tendsto_zero d hd hfail').comp hφ.tendsto_atTop
  have hqmem : ∀ n, qs n ∈ orthonormalPairSet d := by
    intro n
    simp only [hqs]
    exact failurePairPoint_mem d hd hfail' (φ n)
  have hxb : ∀ n k, |coeffPairLeft (qs n) k| ≤ 1 := fun n k =>
    abs_coeffPairLeft_le_one (hqmem n) k
  have hyb : ∀ n k, |coeffPairRight (qs n) k| ≤ 1 := fun n k =>
    abs_coeffPairRight_le_one (hqmem n) k
  have hcpos : ∀ n, 0 < cs n := by
    intro n
    simp only [hcs]
    exact (failureDatumSeq d hd hfail' (φ n)).c_pos
  have hcone : ∀ n, cs n < 1 := by
    intro n
    simp only [hcs]
    exact (failureDatumSeq d hd hfail' (φ n)).c_lt_one
  have heqn : ∀ n, ∀ j : Fin (2 * (d - 1) - 2),
      Delta ((zeta (cs n)) * (escapePattern d j : ℂ))
        (polyVec (coeffPairLeft (qs n)))
        (polyVec (coeffPairRight (qs n))) = 0 := by
    intro n j
    simp only [hcs, hqs, coeffPairLeft_failurePairPoint,
      coeffPairRight_failurePairPoint]
    exact (failureDatumSeq d hd hfail' (φ n)).delta_zero j
  have heqn' : ∀ n, ∀ j : Fin (2 * (d - 1) - 2),
      rotatedDeltaCoeff (escapePattern d j) (cs n, qs n) = 0 := by
    intro n j
    show Delta ((zeta (cs n)) * ((escapePattern d j : ℝ) : ℂ))
      (polyVec (coeffPairLeft (qs n)))
      (polyVec (coeffPairRight (qs n))) = 0
    exact heqn n j
  -- the limit plane
  have hx1 : ∀ i, |coeffPairLeft p i| ≤ 1 := abs_coeffPairLeft_le_one hpmem
  have hy1 : ∀ i, |coeffPairRight p i| ≤ 1 := abs_coeffPairRight_le_one hpmem
  have hlin1 : LinearIndependent ℝ
      ![polyVec (coeffPairLeft p), polyVec (coeffPairRight p)] :=
    polyVec_pair_linearIndependent_of_mem hpmem
  have hres1 : ∀ s : ℝ, resVal (coeffPairLeft p) (coeffPairRight p) s = 0 :=
    resVal_limit_eq_zero_everywhere hd hctend hqtend heqn'
  obtain ⟨hpol, E, F, N, hfx, hfy, hcop, hlinEF, hbudget,
      hNne, hNdeg, hNnn, hNval⟩ :=
    kernel_data (coeffPairLeft p) (coeffPairRight p) hlin1 hres1
  -- the rotation-angle sequence
  set δs : ℕ → ℝ := fun n => Real.pi / 2 - Real.arccos (cs n) with hδs
  have hδpos : ∀ n, 0 < δs n := by
    intro n
    have harc : Real.arccos (cs n) < Real.pi / 2 :=
      Real.arccos_lt_pi_div_two.mpr (hcpos n)
    simp only [hδs]
    linarith
  have hδtend : Tendsto δs atTop (𝓝 0) := by
    have harc : Tendsto (fun n => Real.arccos (cs n)) atTop
        (𝓝 (Real.pi / 2)) := by
      have hcont := (Real.continuous_arccos.tendsto (0 : ℝ)).comp hctend
      simpa [Function.comp_def, Real.arccos_zero] using hcont
    have hsub := harc.const_sub (Real.pi / 2)
    simp only [hδs]
    simpa using hsub
  -- the failing equations in divided-angle form
  have hsin0 : ∀ n, ∀ j : Fin (2 * (d - 1) - 2),
      sinSum (Real.pi / 2 - δs n)
        (coeffPairLeft (qs n)) (coeffPairRight (qs n))
        (escapePattern d j) = 0 := by
    intro n j
    have h := heqn n j
    rw [zeta_eq_exp (le_of_lt (hcpos n)) (le_of_lt (hcone n))] at h
    have hangle : Real.pi / 2 - δs n = Real.arccos (cs n) := by
      simp only [hδs]
      ring
    rw [hangle, ← delta_eq_sinSum]
    exact h
  -- constants
  set K : ℝ := (d : ℝ) ^ (2 * d + 2) with hK
  set J : ℝ := (d : ℝ) ^ (2 * d + 1) with hJ
  have hJ0 : (0 : ℝ) ≤ J := by
    rw [hJ]
    positivity
  -- first-order estimate at pattern points
  have hfirst : ∀ n, δs n * (d : ℝ) ≤ 1 → ∀ j : Fin (2 * (d - 1) - 2),
      |resVal (coeffPairLeft (qs n)) (coeffPairRight (qs n))
        (escapePattern d j)| ≤ δs n * (J + J) := by
    intro n hδd j
    have hδabs : |δs n| * (d : ℝ) ≤ 1 := by
      rwa [abs_of_pos (hδpos n)]
    have h1 := sinSum_first_order (by omega : 1 ≤ d)
      (coeffPairLeft (qs n)) (coeffPairRight (qs n))
      (hxb n) (hyb n) (abs_escapePattern_le d j) hδabs
    rw [hsin0 n j] at h1
    have hjb : |jetCoeff (coeffPairLeft (qs n)) (coeffPairRight (qs n))
        (escapePattern d j)| ≤ J := by
      rw [hJ]
      exact abs_jetCoeff_le (by omega) _ _ (hxb n) (hyb n)
        (abs_escapePattern_le d j)
    have hδjet : |δs n * jetCoeff (coeffPairLeft (qs n))
        (coeffPairRight (qs n)) (escapePattern d j)| ≤ δs n * J := by
      rw [abs_mul, abs_of_pos (hδpos n)]
      exact mul_le_mul_of_nonneg_left hjb (le_of_lt (hδpos n))
    have hKδ : K * δs n ≤ J := by
      have hKJ : K = J * (d : ℝ) := by
        rw [hK, hJ, ← pow_succ]
      rw [hKJ]
      calc J * (d : ℝ) * δs n = J * (δs n * (d : ℝ)) := by ring
        _ ≤ J * 1 := mul_le_mul_of_nonneg_left hδd hJ0
        _ = J := mul_one J
    have hres_eq : resVal (coeffPairLeft (qs n)) (coeffPairRight (qs n))
        (escapePattern d j)
        = δs n * jetCoeff (coeffPairLeft (qs n)) (coeffPairRight (qs n))
            (escapePattern d j)
          + -(0 - resVal (coeffPairLeft (qs n)) (coeffPairRight (qs n))
                (escapePattern d j)
              + δs n * jetCoeff (coeffPairLeft (qs n))
                  (coeffPairRight (qs n)) (escapePattern d j)) := by
      ring
    calc |resVal (coeffPairLeft (qs n)) (coeffPairRight (qs n))
          (escapePattern d j)|
        = |δs n * jetCoeff (coeffPairLeft (qs n)) (coeffPairRight (qs n))
              (escapePattern d j)
            + -(0 - resVal (coeffPairLeft (qs n)) (coeffPairRight (qs n))
                  (escapePattern d j)
                + δs n * jetCoeff (coeffPairLeft (qs n))
                    (coeffPairRight (qs n)) (escapePattern d j))| := by
          rw [← hres_eq]
      _ ≤ |δs n * jetCoeff (coeffPairLeft (qs n)) (coeffPairRight (qs n))
              (escapePattern d j)|
            + |-(0 - resVal (coeffPairLeft (qs n)) (coeffPairRight (qs n))
                  (escapePattern d j)
                + δs n * jetCoeff (coeffPairLeft (qs n))
                    (coeffPairRight (qs n)) (escapePattern d j))| :=
          abs_add_le _ _
      _ ≤ δs n * J + K * δs n ^ 2 := by
          rw [abs_neg]
          exact add_le_add hδjet h1
      _ = δs n * J + δs n * (K * δs n) := by ring
      _ ≤ δs n * J + δs n * J := by
          have := mul_le_mul_of_nonneg_left hKδ (le_of_lt (hδpos n))
          linarith
      _ = δs n * (J + J) := by ring
  -- node estimate for the correction polynomial
  have hnodeSmall : ∀ n, δs n * (d : ℝ) ≤ 1 → ∀ i : Fin (d - 1),
      |(Rpoly (coeffPairLeft (qs n)) (coeffPairRight (qs n))).eval
        (squareNode d i)| ≤ δs n * (J + J) := by
    intro n hδd i
    obtain ⟨j, hj⟩ := escapePattern_neg_val d (by omega) i
    have h := hfirst n hδd j
    rw [hj, resVal_eq_mul] at h
    have hsq : (-((((i : ℕ) + 1 : ℕ) : ℝ))) ^ 2 = squareNode d i := by
      rw [neg_sq]
      rfl
    rw [hsq, abs_mul, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg ((i : ℕ) + 1))] at h
    have ha1 : (1 : ℝ) ≤ (((i : ℕ) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ (i : ℕ) + 1)
    calc |(Rpoly (coeffPairLeft (qs n)) (coeffPairRight (qs n))).eval
          (squareNode d i)|
        = 1 * |(Rpoly (coeffPairLeft (qs n)) (coeffPairRight (qs n))).eval
            (squareNode d i)| := (one_mul _).symm
      _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ)
            * |(Rpoly (coeffPairLeft (qs n)) (coeffPairRight (qs n))).eval
                (squareNode d i)| :=
          mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
      _ ≤ δs n * (J + J) := h
  -- the rescaled coefficient vectors stay in a fixed closed ball
  set L : ℝ := ∑ j : Fin (d - 1), lagrangeCoeffBound d (j : ℕ) with hL
  have hL0 : (0 : ℝ) ≤ L :=
    Finset.sum_nonneg fun j _ => lagrangeCoeffBound_nonneg d _
  set Rad : ℝ := L * (J + J) with hRad
  have hRad0 : (0 : ℝ) ≤ Rad := by
    rw [hRad]
    exact mul_nonneg hL0 (by linarith)
  set Ts : ℕ → Fin (d - 1) → ℝ := fun n j =>
    if δs n * (d : ℝ) ≤ 1 then
      (δs n)⁻¹ * (Rpoly (coeffPairLeft (qs n))
        (coeffPairRight (qs n))).coeff (j : ℕ)
    else 0 with hTs
  have hTball : ∀ n, Ts n ∈ Metric.closedBall (0 : Fin (d - 1) → ℝ) Rad := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg hRad0]
    intro j
    rw [Real.norm_eq_abs]
    simp only [hTs]
    split_ifs with hgood
    · have hcoeff := coeff_abs_le_of_squareNode_values (by omega : 2 ≤ d)
        (Rpoly (coeffPairLeft (qs n)) (coeffPairRight (qs n)))
        (Rpoly_natDegree_le (by omega) _ _)
        (δs n * (J + J))
        (mul_nonneg (le_of_lt (hδpos n)) (by linarith))
        (hnodeSmall n hgood) (j : ℕ)
      have hLj : lagrangeCoeffBound d (j : ℕ) ≤ L := by
        rw [hL]
        exact Finset.single_le_sum
          (fun j' _ => lagrangeCoeffBound_nonneg d _) (Finset.mem_univ j)
      rw [abs_mul, abs_inv, abs_of_pos (hδpos n)]
      calc (δs n)⁻¹ * |(Rpoly (coeffPairLeft (qs n))
            (coeffPairRight (qs n))).coeff (j : ℕ)|
          ≤ (δs n)⁻¹ * (lagrangeCoeffBound d (j : ℕ) * (δs n * (J + J))) :=
            mul_le_mul_of_nonneg_left hcoeff
              (inv_nonneg.mpr (le_of_lt (hδpos n)))
        _ = lagrangeCoeffBound d (j : ℕ) * (J + J)
              * ((δs n)⁻¹ * δs n) := by ring
        _ = lagrangeCoeffBound d (j : ℕ) * (J + J) := by
            rw [inv_mul_cancel₀ (ne_of_gt (hδpos n)), mul_one]
        _ ≤ L * (J + J) := by
            apply mul_le_mul_of_nonneg_right hLj
            linarith
        _ = Rad := hRad.symm
    · simpa using hRad0
  obtain ⟨T, -, ψ, hψ, hTtend⟩ :=
    (isCompact_closedBall (0 : Fin (d - 1) → ℝ) Rad).tendsto_subseq hTball
  -- eventual honesty of the rescaled sequence along the second subsequence
  have hδψ : Tendsto (fun n => δs (ψ n)) atTop (𝓝 0) :=
    hδtend.comp hψ.tendsto_atTop
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast (by omega : 0 < d)
  have hgoodev : ∀ᶠ n in atTop, δs (ψ n) * (d : ℝ) ≤ 1 := by
    have h1d : (0 : ℝ) < 1 / (d : ℝ) := by positivity
    filter_upwards [hδψ (Iio_mem_nhds h1d)] with n hn
    exact le_of_lt ((lt_div_iff₀ hdpos).mp hn)
  -- the limit jet relation at every pattern point
  have hkey : ∀ j : Fin (2 * (d - 1) - 2),
      (escapePattern d j)
          * (polyVec T).eval ((escapePattern d j) ^ 2)
        = jetCoeff (coeffPairLeft p) (coeffPairRight p)
            (escapePattern d j) := by
    intro j
    set s : ℝ := escapePattern d j with hsdef
    set a : ℕ → ℝ := fun n =>
      jetCoeff (coeffPairLeft (qs (ψ n))) (coeffPairRight (qs (ψ n))) s
        - s * ∑ k : Fin (d - 1), Ts (ψ n) k * (s ^ 2) ^ (k : ℕ) with ha
    have hpairψ : Tendsto (fun n => qs (ψ n)) atTop (𝓝 p) :=
      hqtend.comp hψ.tendsto_atTop
    have hjt : Tendsto (fun n =>
        jetCoeff (coeffPairLeft (qs (ψ n))) (coeffPairRight (qs (ψ n))) s)
        atTop (𝓝 (jetCoeff (coeffPairLeft p) (coeffPairRight p) s)) := by
      have hcont := (continuous_jetPair (d := d) s).continuousAt (x := p)
      exact hcont.tendsto.comp hpairψ
    have hTk : ∀ k : Fin (d - 1),
        Tendsto (fun n => Ts (ψ n) k) atTop (𝓝 (T k)) := by
      intro k
      exact ((continuous_apply k).continuousAt (x := T)).tendsto.comp hTtend
    have hsumt : Tendsto
        (fun n => ∑ k : Fin (d - 1), Ts (ψ n) k * (s ^ 2) ^ (k : ℕ)) atTop
        (𝓝 (∑ k : Fin (d - 1), T k * (s ^ 2) ^ (k : ℕ))) :=
      tendsto_finsetSum _ fun k _ => (hTk k).mul_const _
    have hat : Tendsto a atTop
        (𝓝 (jetCoeff (coeffPairLeft p) (coeffPairRight p) s
          - s * ∑ k : Fin (d - 1), T k * (s ^ 2) ^ (k : ℕ))) := by
      simp only [ha]
      exact hjt.sub (hsumt.const_mul s)
    have hbound : ∀ᶠ n in atTop, |a n| ≤ K * δs (ψ n) := by
      filter_upwards [hgoodev] with n hgood
      have hδn := hδpos (ψ n)
      have hsum : (∑ k : Fin (d - 1), Ts (ψ n) k * (s ^ 2) ^ (k : ℕ))
          = (δs (ψ n))⁻¹ * (Rpoly (coeffPairLeft (qs (ψ n)))
              (coeffPairRight (qs (ψ n)))).eval (s ^ 2) := by
        have hev : (Rpoly (coeffPairLeft (qs (ψ n)))
            (coeffPairRight (qs (ψ n)))).eval (s ^ 2)
            = ∑ k ∈ Finset.range (d - 1),
                (Rpoly (coeffPairLeft (qs (ψ n)))
                  (coeffPairRight (qs (ψ n)))).coeff k * (s ^ 2) ^ k :=
          Polynomial.eval_eq_sum_range'
            (lt_of_le_of_lt (Rpoly_natDegree_le (by omega) _ _)
              (by omega)) _
        have hfin := Fin.sum_univ_eq_sum_range
          (fun k => (Rpoly (coeffPairLeft (qs (ψ n)))
            (coeffPairRight (qs (ψ n)))).coeff k * (s ^ 2) ^ k)
          (d - 1)
        rw [hev, ← hfin, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [hTs, if_pos hgood]
        ring
      have h1 := sinSum_first_order (by omega : 1 ≤ d)
        (coeffPairLeft (qs (ψ n))) (coeffPairRight (qs (ψ n)))
        (hxb (ψ n)) (hyb (ψ n)) (abs_escapePattern_le d j)
        (by rwa [abs_of_pos hδn] : |δs (ψ n)| * (d : ℝ) ≤ 1)
      rw [hsin0 (ψ n) j] at h1
      have haeq : a n = (δs (ψ n))⁻¹
          * (0 - resVal (coeffPairLeft (qs (ψ n)))
                (coeffPairRight (qs (ψ n))) s
              + δs (ψ n) * jetCoeff (coeffPairLeft (qs (ψ n)))
                  (coeffPairRight (qs (ψ n))) s) := by
        simp only [ha]
        rw [hsum, resVal_eq_mul]
        field_simp
        ring
      rw [haeq, abs_mul, abs_inv, abs_of_pos hδn]
      calc (δs (ψ n))⁻¹
            * |0 - resVal (coeffPairLeft (qs (ψ n)))
                  (coeffPairRight (qs (ψ n))) s
                + δs (ψ n) * jetCoeff (coeffPairLeft (qs (ψ n)))
                    (coeffPairRight (qs (ψ n))) s|
          ≤ (δs (ψ n))⁻¹ * (K * δs (ψ n) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hδn))
        _ = K * δs (ψ n) := by
            field_simp
    have hKδt : Tendsto (fun n => K * δs (ψ n)) atTop (𝓝 0) := by
      have := hδψ.const_mul K
      simpa using this
    have habs0 : Tendsto (fun n => |a n|) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _)
        hbound hKδt
    have habsL : Tendsto (fun n => |a n|) atTop
        (𝓝 |jetCoeff (coeffPairLeft p) (coeffPairRight p) s
          - s * ∑ k : Fin (d - 1), T k * (s ^ 2) ^ (k : ℕ)|) :=
      (continuous_abs.tendsto _).comp hat
    have hzero : jetCoeff (coeffPairLeft p) (coeffPairRight p) s
        - s * ∑ k : Fin (d - 1), T k * (s ^ 2) ^ (k : ℕ) = 0 :=
      abs_eq_zero.mp (tendsto_nhds_unique habsL habs0)
    rw [eval_polyVec]
    linarith [hzero]
  -- assemble the data package
  refine ⟨hpol.natDegree, max E.natDegree F.natDegree, N, E, F, polyVec T,
    hbudget, hNne, hNdeg, hNnn, le_max_left _ _, le_max_right _ _, hcop,
    hlinEF, ?_, ?_⟩
  · have := polyVec_natDegree_le T
    omega
  · intro m hm1 hm3
    obtain ⟨jp, hjp⟩ := escapePattern_pos_val d hd m hm1 hm3
    obtain ⟨jm, hjm⟩ := escapePattern_negm_val d hd m hm1 hm3
    have hpos := hkey jp
    rw [hjp] at hpos
    have hneg := hkey jm
    rw [hjm, neg_sq] at hneg
    have hIdp := jet_identity (coeffPairLeft p) (coeffPairRight p) hx1 hy1
      hpol E F N hfx hfy hNval (m : ℝ)
    have hIdn := jet_identity (coeffPairLeft p) (coeffPairRight p) hx1 hy1
      hpol E F N hfx hfy hNval (-(m : ℝ))
    have heven : jetCoeff (coeffPairLeft p) (coeffPairRight p) (-(m : ℝ))
        = jetCoeff (coeffPairLeft p) (coeffPairRight p) (m : ℝ) := by
      rw [hIdn, hIdp]
      simp only [neg_sq]
    obtain ⟨hRt0, hJ0'⟩ := paired_limit_values_vanish (polyVec T)
      (jetCoeff (coeffPairLeft p) (coeffPairRight p)) m hm1 hpos hneg heven
    have hprod : N.eval ((m : ℝ) ^ 2)
        * (Polynomial.derivative E * F - E * Polynomial.derivative F).eval
            (-((m : ℝ) ^ 2)) = 0 := by
      have h := hIdp
      rw [hJ0'] at h
      have h' : (-2 * (m : ℝ) ^ 2)
          * (N.eval ((m : ℝ) ^ 2)
              * (Polynomial.derivative E * F
                  - E * Polynomial.derivative F).eval (-((m : ℝ) ^ 2)))
          = 0 := by
        linear_combination -h
      rcases mul_eq_zero.mp h' with h2 | hNG
      · have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        nlinarith
      · exact hNG
    have hw : (Polynomial.wronskian E F).eval (-((m : ℝ) ^ 2))
        = -((Polynomial.derivative E * F
            - E * Polynomial.derivative F).eval (-((m : ℝ) ^ 2))) := by
      simp only [Polynomial.wronskian, Polynomial.eval_sub,
        Polynomial.eval_mul]
      ring
    constructor
    · rw [hRt0, hw]
      linear_combination (-(2 * (m : ℝ) ^ 2)) * hprod
    · rw [hRt0, hw]
      linear_combination (-(2 * (m : ℝ) ^ 2)) * hprod

end

end PhaseRetrieval
