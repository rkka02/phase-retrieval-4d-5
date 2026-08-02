/-
The frame theorem: a strong separator plus 2n+1 real anchors is a
phase-retrieving family of 4d−5 vectors (d = n+1).
blueprint: thm:frame_from_separator. Proof source: paper §3, label
`thm:frame` (numbering shifts between revisions; the label is stable).
Fully provable modulo ZeroFlip (budget counting; no axioms).
-/
import PhaseRetrieval.ZeroFlip

open Polynomial

namespace PhaseRetrieval

/-! The small collection of lemmas below keeps the proof in coefficient-vector
coordinates.  In particular, `signalPoly` is exactly mathlib's `Polynomial.ofFn`,
so no choice of a basis is hidden in the passage between signals and polynomials. -/

private theorem signalPoly_eq_ofFn {d : ℕ} (x : Fin d → ℂ) :
    signalPoly x = Polynomial.ofFn d x := by
  simp only [signalPoly, Polynomial.ofFn_eq_sum_monomial,
    Polynomial.C_mul_X_pow_eq_monomial]

private theorem signalPoly_natDegree_lt {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℂ) :
    (signalPoly x).natDegree < d := by
  rw [signalPoly_eq_ofFn]
  exact Polynomial.ofFn_natDegree_lt hd x

private theorem signalPoly_injective {d : ℕ} :
    Function.Injective (signalPoly : (Fin d → ℂ) → Polynomial ℂ) := by
  intro x y hxy
  apply Polynomial.injective_ofFn d
  simpa only [← signalPoly_eq_ofFn] using hxy

private theorem eval_mirror (p : Polynomial ℂ) (z : ℂ) :
    (mirror p).eval z = starRingEnd ℂ (p.eval (starRingEnd ℂ z)) := by
  change (p.map (starRingEnd ℂ)).eval z = _
  conv_lhs => rw [show z = starRingEnd ℂ (starRingEnd ℂ z) by simp]
  exact Polynomial.eval_map_apply (p := p) (f := starRingEnd ℂ) (starRingEnd ℂ z)

private theorem eval_mul_mirror_ofReal (p : Polynomial ℂ) (r : ℝ) :
    (p * mirror p).eval (r : ℂ) = (‖p.eval (r : ℂ)‖ ^ 2 : ℝ) := by
  rw [Polynomial.eval_mul, eval_mirror]
  rw [Complex.conj_ofReal]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  ring

private theorem mirror_mirror (p : Polynomial ℂ) : mirror (mirror p) = p := by
  ext j
  simp [mirror]

private theorem mirror_natDegree (p : Polynomial ℂ) :
    (mirror p).natDegree = p.natDegree := by
  apply Polynomial.natDegree_map_eq_of_injective
  intro a b hab
  simpa using congrArg (starRingEnd ℂ) hab

private theorem mirror_smul (a : ℂ) (p : Polynomial ℂ) :
    mirror (a • p) = (starRingEnd ℂ a) • mirror p := by
  ext j
  simp [mirror, Polynomial.smul_eq_C_mul]

private noncomputable def realPartPoly (p : Polynomial ℂ) : Polynomial ℝ :=
  ⟨⟨Finsupp.mapRange Complex.re (by simp) p.toFinsupp.coeff⟩⟩

private noncomputable def imagPartPoly (p : Polynomial ℂ) : Polynomial ℝ :=
  ⟨⟨Finsupp.mapRange Complex.im (by simp) p.toFinsupp.coeff⟩⟩

@[simp] private theorem coeff_realPartPoly (p : Polynomial ℂ) (j : ℕ) :
    (realPartPoly p).coeff j = (p.coeff j).re := by
  simp [realPartPoly, Polynomial.coeff]

@[simp] private theorem coeff_imagPartPoly (p : Polynomial ℂ) (j : ℕ) :
    (imagPartPoly p).coeff j = (p.coeff j).im := by
  simp [imagPartPoly, Polynomial.coeff]

private theorem complex_of_parts (p : Polynomial ℂ) :
    (realPartPoly p).map (algebraMap ℝ ℂ) +
        Polynomial.C Complex.I * (imagPartPoly p).map (algebraMap ℝ ℂ) = p := by
  ext j
  apply Complex.ext <;> simp

private theorem mirror_eq_parts (p : Polynomial ℂ) :
    mirror p = (realPartPoly p).map (algebraMap ℝ ℂ) -
        Polynomial.C Complex.I * (imagPartPoly p).map (algebraMap ℝ ℂ) := by
  ext j
  apply Complex.ext <;> simp [mirror]

private theorem realPartPoly_natDegree_le (p : Polynomial ℂ) {n : ℕ}
    (hp : p.natDegree ≤ n) : (realPartPoly p).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  have hcoeff : p.coeff j = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hj)
  simp [hcoeff]

private theorem imagPartPoly_natDegree_le (p : Polynomial ℂ) {n : ℕ}
    (hp : p.natDegree ≤ n) : (imagPartPoly p).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  have hcoeff : p.coeff j = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hj)
  simp [hcoeff]

private theorem deltaC_self_mirror_eq_zero (p : Polynomial ℂ) (z : ℂ)
    (h : ‖p.eval z‖ = ‖(mirror p).eval z‖) : DeltaC z p (mirror p) = 0 := by
  rw [eval_mirror] at h
  rw [Complex.norm_conj] at h
  have hsq : Complex.normSq (p.eval z) =
      Complex.normSq (p.eval (starRingEnd ℂ z)) := by
    simpa only [Complex.normSq_eq_norm_sq] using congrArg (fun x : ℝ => x ^ 2) h
  change p.eval z * (mirror p).eval (starRingEnd ℂ z) -
      p.eval (starRingEnd ℂ z) * (mirror p).eval z = 0
  rw [eval_mirror, eval_mirror]
  rw [show starRingEnd ℂ (starRingEnd ℂ z) = z by simp]
  calc
    p.eval z * starRingEnd ℂ (p.eval z) -
          p.eval (starRingEnd ℂ z) * starRingEnd ℂ (p.eval (starRingEnd ℂ z)) =
        (Complex.normSq (p.eval z) : ℂ) -
          (Complex.normSq (p.eval (starRingEnd ℂ z)) : ℂ) := by
            simp only [Complex.normSq_eq_conj_mul_self]
            ring
    _ = 0 := by rw [hsq, sub_self]

private theorem linearIndependent_parts (p : Polynomial ℂ)
    (hp : LinearIndependent ℂ ![p, mirror p]) :
    LinearIndependent ℝ ![realPartPoly p, imagPartPoly p] := by
  rw [LinearIndependent.pair_iff] at hp ⊢
  intro a b hab
  have hcomb : ((a : ℂ) - Complex.I * (b : ℂ)) • p +
      ((a : ℂ) + Complex.I * (b : ℂ)) • mirror p = 0 := by
    ext j
    have hj := congrArg (fun q : Polynomial ℝ => q.coeff j) hab
    apply Complex.ext
    · simp [mirror] at hj ⊢
      nlinarith
    · simp [mirror]
      ring
  obtain ⟨ha, _⟩ := hp _ _ hcomb
  have hare := congrArg Complex.re ha
  have haim := congrArg Complex.im ha
  constructor
  · simpa using hare
  · simpa using neg_eq_zero.mp (by simpa using haim)

private theorem phase_of_mirror_dependent (p : Polynomial ℂ) (hp0 : p ≠ 0)
    (hdep : ¬ LinearIndependent ℂ ![p, mirror p]) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ mirror p = Polynomial.C a * p := by
  rw [LinearIndependent.pair_iff' hp0] at hdep
  push_neg at hdep
  obtain ⟨a, ha⟩ := hdep
  have hinv : p = (starRingEnd ℂ a * a) • p := by
    calc
      p = mirror (mirror p) := (mirror_mirror p).symm
      _ = mirror (a • p) := by rw [ha]
      _ = (starRingEnd ℂ a) • mirror p := mirror_smul a p
      _ = (starRingEnd ℂ a) • (a • p) := by rw [ha]
      _ = (starRingEnd ℂ a * a) • p := by rw [smul_smul]
  have hone : starRingEnd ℂ a * a = 1 := by
    have hz : (1 - starRingEnd ℂ a * a) • p = 0 := by
      rw [sub_smul, one_smul, ← hinv, sub_self]
    have hs := (smul_eq_zero.mp hz).resolve_right hp0
    exact (sub_eq_zero.mp hs).symm
  have hnormmul := congrArg norm hone
  have hnorm : ‖a‖ = 1 := by
    simp only [norm_mul, Complex.norm_conj, norm_one] at hnormmul
    nlinarith [norm_nonneg a]
  refine ⟨a, hnorm, ?_⟩
  simpa only [Polynomial.smul_eq_C_mul] using ha.symm

private theorem signalPoly_smul {d : ℕ} (a : ℂ) (x : Fin d → ℂ) :
    signalPoly (a • x) = a • signalPoly x := by
  simp only [signalPoly_eq_ofFn, map_smul]

private theorem signalPoly_toFn {d : ℕ} (p : Polynomial ℂ) (hp : p.natDegree < d) :
    signalPoly (Polynomial.toFn d p) = p := by
  rw [signalPoly_eq_ofFn, Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hp]

private theorem linearIndependent_map_real (U V : Polynomial ℝ)
    (h : LinearIndependent ℝ ![U, V]) :
    LinearIndependent ℂ ![U.map (algebraMap ℝ ℂ), V.map (algebraMap ℝ ℂ)] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b hab
  have hre : a.re • U + b.re • V = 0 := by
    ext j
    have hj := congrArg (fun p : Polynomial ℂ => (p.coeff j).re) hab
    simpa [Polynomial.smul_eq_C_mul] using hj
  have him : a.im • U + b.im • V = 0 := by
    ext j
    have hj := congrArg (fun p : Polynomial ℂ => (p.coeff j).im) hab
    simpa [Polynomial.smul_eq_C_mul] using hj
  obtain ⟨har, hbr⟩ := h _ _ hre
  obtain ⟨hai, hbi⟩ := h _ _ him
  constructor <;> apply Complex.ext <;> simp_all

private theorem isPhaseRetrievable_reindex {d m m' : ℕ}
    (A : Fin m → Fin d → ℂ) (e : Fin m' ≃ Fin m) (hA : IsPhaseRetrievable A) :
    IsPhaseRetrievable (fun j => A (e j)) := by
  intro x y hxy
  apply hA x y
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  exact hxy i

private theorem natDegree_pos_of_mirror_pair_linearIndependent (p : Polynomial ℂ)
    (hp : LinearIndependent ℂ ![p, mirror p]) : 1 ≤ p.natDegree := by
  by_contra hpos
  have hdeg : p.natDegree = 0 := Nat.eq_zero_of_not_pos hpos
  have hp0 : p ≠ 0 := hp.ne_zero 0
  have hc : p.coeff 0 ≠ 0 := by
    intro hc
    apply hp0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hc, Polynomial.C_0]
  rw [LinearIndependent.pair_iff] at hp
  have hrel : (starRingEnd ℂ (p.coeff 0)) • p +
      (-(p.coeff 0)) • mirror p = 0 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    simp [mirror, Polynomial.smul_eq_C_mul]
    ring
  obtain ⟨_, hneg⟩ := hp _ _ hrel
  exact hc (neg_eq_zero.mp hneg)

/-- Frame from a strong separator (blueprint `thm:frame_from_separator`).
The frame: moment-curve vectors at `2n+1` distinct real anchors and at the
`2n−2` separator points; `d = n+1`, total `4d−5` columns.
Proof plan (paper §3): real anchors give the zero-flip normal form
`f = hu, g = ω h u#`; if `u ∦ u#`, the plane `⟨Re u, Im u⟩` survives at least
`(2n−2) − deg h ≥ n+k−2 ≥ 2k−1` secant equations (k = deg u), contradicting
the separator (k = n) or the strong condition (k < n). -/
theorem frameFromSeparator {n : ℕ} (hn : 3 ≤ n)
    (R : Fin (2 * n + 1) → ℝ) (hR : Function.Injective R)
    (Z : Fin (2 * n - 2) → ℂ) (hZ : IsStrongSeparator n Z) :
    IsPhaseRetrievable (d := n + 1)
      (Fin.append (fun j => momentCurve (n + 1) (R j))
                  (fun j => momentCurve (n + 1) (Z j))) := by
  intro x y hxy
  let f : Polynomial ℂ := signalPoly x
  let g : Polynomial ℂ := signalPoly y
  have hf : f.natDegree ≤ n := by
    dsimp only [f]
    exact Nat.lt_succ_iff.mp (signalPoly_natDegree_lt (by omega) x)
  have hg : g.natDegree ≤ n := by
    dsimp only [g]
    exact Nat.lt_succ_iff.mp (signalPoly_natDegree_lt (by omega) y)
  have hreal (j : Fin (2 * n + 1)) :
      ‖f.eval (R j : ℂ)‖ = ‖g.eval (R j : ℂ)‖ := by
    have hm := hxy (Fin.castAdd (2 * n - 2) j)
    simpa [f, g, meas_momentCurve] using hm
  have hfm : (mirror f).natDegree ≤ n := by simpa [mirror_natDegree] using hf
  have hgm : (mirror g).natDegree ≤ n := by simpa [mirror_natDegree] using hg
  have hff : (f * mirror f).natDegree ≤ 2 * n := by
    refine Polynomial.natDegree_mul_le.trans ?_
    omega
  have hgg : (g * mirror g).natDegree ≤ 2 * n := by
    refine Polynomial.natDegree_mul_le.trans ?_
    omega
  have hprod : f * mirror f = g * mirror g := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq
        (f := fun j : Fin (2 * n + 1) => (R j : ℂ))
    · exact Complex.ofReal_injective.comp hR
    · intro j
      rw [eval_mul_mirror_ofReal, eval_mul_mirror_ofReal, hreal]
    · simp only [Fintype.card_fin]
      omega
  by_cases hf0 : f = 0
  · have hgprod : g * mirror g = 0 := by rw [← hprod, hf0, zero_mul]
    have hg0 : g = 0 := by
      rcases mul_eq_zero.mp hgprod with hg0 | hmg0
      · exact hg0
      · have hh := congrArg mirror hmg0
        simpa [mirror] using hh
    have hx0 : x = 0 := by
      apply signalPoly_injective
      simpa [f, signalPoly] using hf0
    have hy0 : y = 0 := by
      apply signalPoly_injective
      simpa [g, signalPoly] using hg0
    refine ⟨1, norm_one, ?_⟩
    simp [hx0, hy0]
  obtain ⟨hp, u, ω, hω, hfu, hgu, hdeg⟩ := zeroFlip f g hf hg hprod
  have hhp0 : hp ≠ 0 := by
    intro hzero
    apply hf0
    rw [hfu, hzero, zero_mul]
  have hu0 : u ≠ 0 := by
    intro hzero
    apply hf0
    rw [hfu, hzero, mul_zero]
  have hZinj : Function.Injective Z := by
    intro j k hjk
    by_contra hne
    exact (hZ.1.2.1 j k hne).1 hjk
  have hnonreal (j : Fin (2 * n - 2)) : (Z j).im ≠ 0 := hZ.1.1 j
  have hsepNorm (j : Fin (2 * n - 2)) :
      ‖f.eval (Z j)‖ = ‖g.eval (Z j)‖ := by
    have hm := hxy (Fin.natAdd (2 * n + 1) j)
    simpa [f, g, meas_momentCurve] using hm
  let eaten : Finset (Fin (2 * n - 2)) :=
    Finset.univ.filter fun j => hp.eval (Z j) = 0
  let live : Finset (Fin (2 * n - 2)) :=
    Finset.univ.filter fun j => hp.eval (Z j) ≠ 0
  have heaten : eaten.card ≤ hp.natDegree := by
    by_contra hcard
    have hlt : hp.natDegree < Fintype.card eaten := by
      simpa only [Fintype.card_coe] using Nat.lt_of_not_ge hcard
    have hzero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hp
      (f := fun j : eaten => Z j.1)
      (fun a b hab => Subtype.ext (hZinj hab))
      (fun j => by
        have hj : (j : Fin (2 * n - 2)) ∈
            Finset.univ.filter (fun i => hp.eval (Z i) = 0) := j.property
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj) hlt
    exact hhp0 hzero
  have hpartition : eaten.card + live.card = 2 * n - 2 := by
    simpa only [eaten, live, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * n - 2))))
        (fun j => hp.eval (Z j) = 0))
  have hliveNorm (j : Fin (2 * n - 2)) (hj : j ∈ live) :
      ‖u.eval (Z j)‖ = ‖(mirror u).eval (Z j)‖ := by
    have hm := hsepNorm j
    rw [hfu, hgu] at hm
    simp only [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, hω, one_mul] at hm
    have hne : hp.eval (Z j) ≠ 0 := by simpa [live] using hj
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hne) hm
  have hliveDelta (j : Fin (2 * n - 2)) (hj : j ∈ live) :
      DeltaC (Z j) u (mirror u) = 0 :=
    deltaC_self_mirror_eq_zero u (Z j) (hliveNorm j hj)
  have hdependent : ¬ LinearIndependent ℂ ![u, mirror u] := by
    intro hlin
    let k := u.natDegree
    have hkpos : 1 ≤ k := natDegree_pos_of_mirror_pair_linearIndependent u hlin
    by_cases hkn : k = n
    · have hhpdeg : hp.natDegree = 0 := by
        dsimp only [k] at hkn
        omega
      have heaten0 : eaten = ∅ := by
        apply Finset.card_eq_zero.mp
        omega
      have hallLive (j : Fin (2 * n - 2)) : j ∈ live := by
        have hne : hp.eval (Z j) ≠ 0 := by
          intro hz
          have : j ∈ eaten := by simp [eaten, hz]
          simpa [heaten0] using this
        simpa [live] using hne
      have hrealLin := linearIndependent_parts u hlin
      exact (hZ.1.2.2 (realPartPoly u) (imagPartPoly u)
        (realPartPoly_natDegree_le u (by simpa [k, hkn]))
        (imagPartPoly_natDegree_le u (by simpa [k, hkn]))
        (fun j => by
          have hpivot := sq_abs_sub_sq_abs_mirror (Z j) (realPartPoly u) (imagPartPoly u)
          dsimp only at hpivot
          rw [complex_of_parts u] at hpivot
          have hn := hliveNorm j (hallLive j)
          rw [hn, sub_self] at hpivot
          nlinarith)) hrealLin
    · have hklt : k < n := by
        dsimp only [k]
        omega
      have hliveCard : 2 * k - 1 ≤ live.card := by omega
      obtain ⟨I, hIlive, hIcard⟩ := Finset.exists_subset_card_eq hliveCard
      exact (hZ.2 k hkpos hklt I hIcard u (mirror u)
        (by simp [k])
        (by simp [k, mirror_natDegree])
        (fun j hj => hliveDelta j (hIlive hj))) hlin
  obtain ⟨a, ha, hmirror⟩ := phase_of_mirror_dependent u hu0 hdependent
  refine ⟨ω * a, by simpa [norm_mul, hω, ha], ?_⟩
  apply signalPoly_injective
  rw [signalPoly_smul]
  change g = (ω * a) • f
  rw [hgu, hmirror, hfu]
  simp only [Polynomial.smul_eq_C_mul, Polynomial.C_mul]
  ring

/-- Consequence in the headline form: a strong `(d−1)`-separator gives `PR d`.
Column count: `(2(d−1)+1) + (2(d−1)−2) = 4d−5`. -/
theorem pr_of_strongSeparator {d : ℕ} (hd : 4 ≤ d)
    (Z : Fin (2 * (d - 1) - 2) → ℂ) (hZ : IsStrongSeparator (d - 1) Z) :
    PR d := by
  let R : Fin (2 * (d - 1) + 1) → ℝ := fun j => j.1
  have hR : Function.Injective R := by
    intro j k hjk
    apply Fin.ext
    change (j.val : ℝ) = (k.val : ℝ) at hjk
    exact_mod_cast hjk
  let A₀ : Fin ((2 * (d - 1) + 1) + (2 * (d - 1) - 2)) → Fin d → ℂ :=
    Fin.append (fun j => momentCurve d (R j)) (fun j => momentCurve d (Z j))
  have hA₀ : IsPhaseRetrievable A₀ := by
    have hbase := frameFromSeparator (n := d - 1) (by omega) R hR Z hZ
    have hdim : d - 1 + 1 = d := by omega
    rw [hdim] at hbase
    exact hbase
  let e : Fin (4 * d - 5) ≃
      Fin ((2 * (d - 1) + 1) + (2 * (d - 1) - 2)) :=
    finCongr (by omega)
  exact ⟨fun j => A₀ (e j), isPhaseRetrievable_reindex A₀ e hA₀⟩

/-- Converse direction used for propagation (paper Cor. 5.2 proof): a
phase-retrieving moment-curve family with `2d−1` real anchors and `2d−4`
non-real points makes those points a `(d−1)`-separator. Elementary from the
pivot identity. -/
theorem separator_of_pr_frame {d : ℕ} (hd : 4 ≤ d)
    (R : Fin (2 * d - 1) → ℝ) (hR : Function.Injective R)
    (Z : Fin (2 * (d - 1) - 2) → ℂ)
    (him : ∀ j, (Z j).im ≠ 0)
    (hdist : ∀ j k, j ≠ k → Z j ≠ Z k ∧ Z j ≠ starRingEnd ℂ (Z k))
    (hPR : IsPhaseRetrievable (d := d)
      (Fin.append (fun j => momentCurve d (R j))
                  (fun j => momentCurve d (Z j)))) :
    IsSeparator (d - 1) Z := by
  refine ⟨him, hdist, ?_⟩
  intro U V hU hV hDelta hlin
  let Uc : Polynomial ℂ := U.map (algebraMap ℝ ℂ)
  let Vc : Polynomial ℂ := V.map (algebraMap ℝ ℂ)
  let u : Polynomial ℂ := Uc + Polynomial.C Complex.I * Vc
  have hUc : Uc.natDegree ≤ d - 1 :=
    Polynomial.natDegree_map_le.trans hU
  have hVc : Vc.natDegree ≤ d - 1 :=
    Polynomial.natDegree_map_le.trans hV
  have hu : u.natDegree < d := by
    have hsum : u.natDegree ≤ d - 1 := by
      dsimp only [u]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le hUc ?_)
      rw [Polynomial.natDegree_C_mul (by exact Complex.I_ne_zero)]
      exact hVc
    omega
  have hmu : (mirror u).natDegree < d := by simpa [mirror_natDegree] using hu
  let x : Fin d → ℂ := Polynomial.toFn d u
  let y : Fin d → ℂ := Polynomial.toFn d (mirror u)
  have hxpoly : signalPoly x = u := by
    simpa only [x] using signalPoly_toFn u hu
  have hypoly : signalPoly y = mirror u := by
    simpa only [y] using signalPoly_toFn (mirror u) hmu
  have hmeasure : ∀ j, meas
      ((Fin.append (fun j => momentCurve d (R j))
        (fun j => momentCurve d (Z j))) j) x =
      meas ((Fin.append (fun j => momentCurve d (R j))
        (fun j => momentCurve d (Z j))) j) y := by
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro jr
      rw [Fin.append_left, meas_momentCurve, meas_momentCurve, hxpoly, hypoly,
        eval_mirror]
      simp
    · intro jz
      rw [Fin.append_right, meas_momentCurve, meas_momentCurve, hxpoly, hypoly]
      have hpivot := sq_abs_sub_sq_abs_mirror (Z jz) U V
      dsimp only at hpivot
      change ‖u.eval (Z jz)‖ = ‖(mirror u).eval (Z jz)‖
      have hform :
          U.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I *
              V.map (algebraMap ℝ ℂ) = u := rfl
      rw [hform] at hpivot
      have hz := hDelta jz
      rw [hz, mul_zero] at hpivot
      nlinarith [norm_nonneg (u.eval (Z jz)), norm_nonneg ((mirror u).eval (Z jz))]
  obtain ⟨ω, hω, hyx⟩ := hPR x y hmeasure
  have hpolyphase : mirror u = ω • u := by
    have hp := congrArg signalPoly hyx
    rw [hypoly, signalPoly_smul, hxpoly] at hp
    exact hp
  have hlinC := linearIndependent_map_real U V hlin
  rw [LinearIndependent.pair_iff] at hlinC
  have hmirroru : mirror u = Uc - Polynomial.C Complex.I * Vc := by
    dsimp only [u, Uc, Vc]
    ext j
    apply Complex.ext <;> simp [mirror]
  have hrelation : (1 - ω) • Uc + (-Complex.I - ω * Complex.I) • Vc = 0 := by
    rw [hmirroru] at hpolyphase
    dsimp only [u] at hpolyphase
    ext j
    have hj := congrArg (fun q : Polynomial ℂ => q.coeff j) hpolyphase
    simp at hj ⊢
    calc
      (1 - ω) * Uc.coeff j + (-Complex.I - ω * Complex.I) * Vc.coeff j =
          (Uc.coeff j - Complex.I * Vc.coeff j) -
            (ω * Uc.coeff j + ω * (Complex.I * Vc.coeff j)) := by ring
      _ = 0 := sub_eq_zero.mpr hj
  obtain ⟨hωone, hI⟩ := hlinC _ _ hrelation
  have : ω = 1 := (sub_eq_zero.mp hωone).symm
  subst ω
  have hIi := congrArg Complex.im hI
  norm_num at hIi

end PhaseRetrieval
