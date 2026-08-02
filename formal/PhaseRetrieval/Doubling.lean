/-
The doubling theorem: strong n-separators produce 2n-separators.
blueprint: thm:doubling. Proof source: paper Theorem 5.1 (§5).
Fully provable modulo ZeroFlip (odd-polynomial root count + budget; no axioms).
-/
import PhaseRetrieval.ZeroFlip

open Polynomial

namespace PhaseRetrieval

private theorem eval_mirror' (p : Polynomial ℂ) (z : ℂ) :
    (mirror p).eval z = starRingEnd ℂ (p.eval (starRingEnd ℂ z)) := by
  change (p.map (starRingEnd ℂ)).eval z = _
  conv_lhs => rw [show z = starRingEnd ℂ (starRingEnd ℂ z) by simp]
  exact Polynomial.eval_map_apply (p := p) (f := starRingEnd ℂ) (starRingEnd ℂ z)

private theorem mirror_map_real (U : Polynomial ℝ) :
    mirror (U.map (algebraMap ℝ ℂ)) = U.map (algebraMap ℝ ℂ) := by
  ext j
  simp [mirror]

private theorem evalC_mul (z : ℂ) (U V : Polynomial ℝ) :
    evalC z (U * V) = evalC z U * evalC z V := by
  simp [evalC, Polynomial.aeval_def]

private theorem evalC_comp_sq (z : ℂ) (U : Polynomial ℝ) :
    evalC z (U.comp (X ^ 2)) = evalC (z ^ 2) U := by
  simp [evalC, Polynomial.aeval_def, Polynomial.eval_comp]

theorem delta_sq_factor (z : ℂ) (hp E F : Polynomial ℝ) :
    Delta z (hp * E.comp (X ^ 2)) (hp * F.comp (X ^ 2)) =
      Complex.normSq (evalC z hp) * Delta (z ^ 2) E F := by
  simp only [Delta]
  rw [evalC_mul, evalC_mul, evalC_comp_sq, evalC_comp_sq,
    evalC_conj z hp]
  have hzsq : (starRingEnd ℂ z) ^ 2 = starRingEnd ℂ (z ^ 2) := by simp
  rw [hzsq, evalC_conj (z ^ 2) F]
  simp [Complex.mul_im, Complex.normSq_apply] <;> ring

private theorem linearIndependent_map_real' (U V : Polynomial ℝ)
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

private theorem im_ne_zero_of_sq_im_ne_zero {z w : ℂ} (hz : z ^ 2 = w)
    (hw : w.im ≠ 0) : z.im ≠ 0 := by
  intro him
  apply hw
  rw [← hz]
  simp [pow_two, Complex.mul_im, him]

private theorem imaginary_ne_of_sq_im_ne_zero (s : ℝ) {z w : ℂ} (hz : z ^ 2 = w)
    (hw : w.im ≠ 0) : (s : ℂ) * Complex.I ≠ z := by
  intro h
  apply hw
  rw [← hz, ← h]
  simp [pow_two, Complex.mul_im]

private noncomputable def scaledDiff (U V : Polynomial ℝ) : Polynomial ℂ :=
  let Uc := U.map (algebraMap ℝ ℂ)
  let Vc := V.map (algebraMap ℝ ℂ)
  Uc.comp (Polynomial.C Complex.I * X) *
      Vc.comp (Polynomial.C (-Complex.I) * X) -
    Uc.comp (Polynomial.C (-Complex.I) * X) *
      Vc.comp (Polynomial.C Complex.I * X)

private theorem scaledDiff_eval (U V : Polynomial ℝ) (s : ℝ) :
    (scaledDiff U V).eval (s : ℂ) =
      2 * Complex.I * (Delta ((s : ℂ) * Complex.I) U V : ℂ) := by
  rw [show (s : ℂ) * Complex.I = Complex.I * (s : ℂ) by ring]
  let ζ : ℂ := Complex.I * (s : ℂ)
  have hζ : starRingEnd ℂ ζ = -ζ := by
    dsimp only [ζ]
    apply Complex.ext <;> simp
  have hscale (P : Polynomial ℝ) (c : ℂ) :
      ((P.map (algebraMap ℝ ℂ)).comp (Polynomial.C c * X)).eval (s : ℂ) =
        evalC (c * (s : ℂ)) P := by
    simp [evalC, Polynomial.aeval_def]
  simp only [scaledDiff, Polynomial.eval_sub, Polynomial.eval_mul]
  rw [hscale U Complex.I, hscale V (-Complex.I),
    hscale U (-Complex.I), hscale V Complex.I]
  rw [show -Complex.I * (s : ℂ) = -ζ by dsimp only [ζ]; ring]
  have hUc : evalC (-ζ) U = starRingEnd ℂ (evalC ζ U) := by
    rw [← hζ]
    exact evalC_conj ζ U
  have hVc : evalC (-ζ) V = starRingEnd ℂ (evalC ζ V) := by
    rw [← hζ]
    exact evalC_conj ζ V
  rw [Delta, hζ, hUc, hVc]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private theorem scaledDiff_eval_neg (U V : Polynomial ℝ) (s : ℝ) :
    (scaledDiff U V).eval (-(s : ℂ)) = -(scaledDiff U V).eval (s : ℂ) := by
  simp [scaledDiff, Polynomial.eval_comp]

private theorem scaledDiff_natDegree_le {n : ℕ} (U V : Polynomial ℝ)
    (hU : U.natDegree ≤ 2 * n) (hV : V.natDegree ≤ 2 * n) :
    (scaledDiff U V).natDegree ≤ 4 * n := by
  have hUm : (U.map (algebraMap ℝ ℂ)).natDegree ≤ 2 * n :=
    Polynomial.natDegree_map_le.trans hU
  have hVm : (V.map (algebraMap ℝ ℂ)).natDegree ≤ 2 * n :=
    Polynomial.natDegree_map_le.trans hV
  have hscale (p : Polynomial ℂ) (hp : p.natDegree ≤ 2 * n) (c : ℂ) :
      (p.comp (Polynomial.C c * X)).natDegree ≤ 2 * n := by
    rw [Polynomial.natDegree_comp]
    have : (Polynomial.C c * (X : Polynomial ℂ)).natDegree ≤ 1 := by
      exact Polynomial.natDegree_mul_le.trans (by simp)
    nlinarith
  dsimp only [scaledDiff]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine Polynomial.natDegree_mul_le.trans ?_
    have := hscale _ hUm Complex.I
    have := hscale _ hVm (-Complex.I)
    omega
  · refine Polynomial.natDegree_mul_le.trans ?_
    have := hscale _ hUm (-Complex.I)
    have := hscale _ hVm Complex.I
    omega

private theorem deltaC_map_real_eq_zero (z : ℂ) (U V : Polynomial ℝ)
    (h : Delta z U V = 0) :
    DeltaC z (U.map (algebraMap ℝ ℂ)) (V.map (algebraMap ℝ ℂ)) = 0 := by
  change evalC z U * evalC (starRingEnd ℂ z) V -
      evalC (starRingEnd ℂ z) U * evalC z V = 0
  rw [evalC_conj z U, evalC_conj z V]
  let w := evalC z U * starRingEnd ℂ (evalC z V)
  have hwim : w.im = 0 := by
    simpa [w, Delta, evalC_conj] using h
  have hwstar : starRingEnd ℂ w = w := Complex.conj_eq_iff_im.mpr hwim
  calc
    evalC z U * starRingEnd ℂ (evalC z V) -
          starRingEnd ℂ (evalC z U) * evalC z V =
        w - starRingEnd ℂ w := by simp [w]
    _ = 0 := by rw [hwstar, sub_self]

private theorem max_natDegree_pos_of_linearIndependent (U V : Polynomial ℝ)
    (h : LinearIndependent ℝ ![U, V]) : 1 ≤ max U.natDegree V.natDegree := by
  by_contra hpos
  have hUdeg : U.natDegree = 0 := by omega
  have hVdeg : V.natDegree = 0 := by omega
  have hU0 : U ≠ 0 := h.ne_zero 0
  have hucoeff : U.coeff 0 ≠ 0 := by
    intro hc
    apply hU0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hUdeg, hc, Polynomial.C_0]
  rw [LinearIndependent.pair_iff] at h
  have hrel : (V.coeff 0) • U + (-(U.coeff 0)) • V = 0 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hUdeg,
      Polynomial.eq_C_of_natDegree_eq_zero hVdeg]
    simp [Polynomial.smul_eq_C_mul]
    ring
  obtain ⟨_, hneg⟩ := h _ _ hrel
  exact hucoeff (neg_eq_zero.mp hneg)

/-- Doubling (blueprint `thm:doubling`). Given a strong `n`-separator `W`,
distinct positive reals `r₁,…,r_{2n}`, and square roots `z_ℓ² = w_ℓ` with all
conjugate pairs disjoint, the list `{i r_j} ∪ {z_ℓ}` is a `2n`-separator.
Proof plan (paper §5): the imaginary block forces the half-turn factorization
via the odd-polynomial root count (`D(s) = s·L(s²)`, `deg L ≤ 2n−1`, `2n` roots
⟹ `L = 0`); then `Δ_z = h(z)h(z̄)·Δ_{z²}` descends the remaining equations,
each absorbed index costing the *real* polynomial `h` two roots (`2e ≤ deg h`),
and the budget `(2n−2) − e ≥ n+k−2 ≥ 2k−1` closes both cases. -/
theorem doubling {n : ℕ} (hn : 2 ≤ n)
    (W : Fin (2 * n - 2) → ℂ) (hW : IsStrongSeparator n W)
    (r : Fin (2 * n) → ℝ) (hr : Function.Injective r) (hrpos : ∀ j, 0 < r j)
    (z : Fin (2 * n - 2) → ℂ) (hz : ∀ ℓ, (z ℓ) ^ 2 = W ℓ)
    (hdisj : ∀ ℓ k, ℓ ≠ k → z ℓ ≠ z k ∧ z ℓ ≠ starRingEnd ℂ (z k)) :
    IsSeparator (2 * n)
      (Fin.append (fun j => (r j : ℂ) * Complex.I) z ∘ Fin.cast (by omega)) := by
  let H₀ : Fin ((2 * n) + (2 * n - 2)) → ℂ :=
    Fin.append (fun j => (r j : ℂ) * Complex.I) z
  let castEq : 2 * (2 * n) - 2 = (2 * n) + (2 * n - 2) := by omega
  let H : Fin (2 * (2 * n) - 2) → ℂ := H₀ ∘ Fin.cast castEq
  change IsSeparator (2 * n) H
  have hWim : ∀ j, (W j).im ≠ 0 := hW.1.1
  have hzim : ∀ j, (z j).im ≠ 0 := fun j =>
    im_ne_zero_of_sq_im_ne_zero (hz j) (hWim j)
  have hH₀im (j : Fin ((2 * n) + (2 * n - 2))) : (H₀ j).im ≠ 0 := by
    refine Fin.addCases ?_ ?_ j
    · intro jr
      simpa [H₀] using ne_of_gt (hrpos jr)
    · intro jz
      simpa [H₀] using hzim jz
  have hH₀sep (j k : Fin ((2 * n) + (2 * n - 2))) (hjk : j ≠ k) :
      H₀ j ≠ H₀ k ∧ H₀ j ≠ starRingEnd ℂ (H₀ k) := by
    let e : Fin (2 * n) ⊕ Fin (2 * n - 2) ≃
        Fin ((2 * n) + (2 * n - 2)) := finSumFinEquiv
    obtain ⟨j', rfl⟩ := e.surjective j
    obtain ⟨k', rfl⟩ := e.surjective k
    rcases j' with a | a <;> rcases k' with b | b
    · have hab : a ≠ b := by
        intro heq
        subst b
        exact hjk rfl
      constructor
      · intro heq
        apply hab
        apply hr
        have hi := congrArg Complex.im heq
        simpa [e, H₀] using hi
      · intro heq
        have hi := congrArg Complex.im heq
        simp [e, H₀] at hi
        nlinarith [hrpos a, hrpos b]
    · constructor
      · simpa [e, H₀] using
          imaginary_ne_of_sq_im_ne_zero (r a) (hz b) (hWim b)
      · intro heq
        have hc := congrArg (starRingEnd ℂ) heq
        have himag : ((-r a : ℝ) : ℂ) * Complex.I = z b := by
          simpa [e, H₀] using hc
        exact imaginary_ne_of_sq_im_ne_zero (-r a) (hz b) (hWim b) himag
    · constructor
      · simpa [e, H₀] using
          (imaginary_ne_of_sq_im_ne_zero (r b) (hz a) (hWim a)).symm
      · intro heq
        have : ((-r b : ℝ) : ℂ) * Complex.I = z a := by
          simpa [e, H₀] using heq.symm
        exact imaginary_ne_of_sq_im_ne_zero (-r b) (hz a) (hWim a) this
    · have hab : a ≠ b := by
        intro heq
        subst b
        exact hjk rfl
      simpa [e, H₀] using hdisj a b hab
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact hH₀im (Fin.cast castEq j)
  · intro j k hjk
    apply hH₀sep (Fin.cast castEq j) (Fin.cast castEq k)
    intro heq
    apply hjk
    exact Fin.cast_injective castEq heq
  · intro U V hU hV hall
    intro hlin
    have himag (j : Fin (2 * n)) : Delta ((r j : ℂ) * Complex.I) U V = 0 := by
      have h := hall (Fin.cast castEq.symm (Fin.castAdd (2 * n - 2) j))
      simpa [H, H₀] using h
    let rootReal : Option (Fin (2 * n) ⊕ Fin (2 * n)) → ℝ
      | none => 0
      | some (Sum.inl j) => r j
      | some (Sum.inr j) => -r j
    have hrootReal : Function.Injective rootReal := by
      intro a b hab
      rcases a with _ | a <;> rcases b with _ | b
      · rfl
      · rcases b with b | b <;> simp [rootReal] at hab
        · nlinarith [hrpos b]
        · nlinarith [hrpos b]
      · rcases a with a | a <;> simp [rootReal] at hab
        · nlinarith [hrpos a]
        · nlinarith [hrpos a]
      · rcases a with a | a <;> rcases b with b | b
        · simp only [rootReal, Option.some.injEq, Sum.inl.injEq]
          exact hr hab
        · simp [rootReal] at hab
          nlinarith [hrpos a, hrpos b]
        · simp [rootReal] at hab
          nlinarith [hrpos a, hrpos b]
        · simp only [rootReal, neg_inj] at hab
          simp only [Option.some.injEq, Sum.inr.injEq]
          exact hr hab
    have hroot (j : Option (Fin (2 * n) ⊕ Fin (2 * n))) :
        (scaledDiff U V).eval (rootReal j : ℂ) = 0 := by
      rcases j with _ | j
      · simp [rootReal, scaledDiff, Polynomial.eval_comp]
      · rcases j with j | j
        · rw [scaledDiff_eval, himag j]
          simp
        · rw [show (rootReal (some (Sum.inr j)) : ℂ) = -(r j : ℂ) by simp [rootReal],
            scaledDiff_eval_neg, scaledDiff_eval, himag j]
          simp
    have hDzero : scaledDiff U V = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
        (f := fun j : Option (Fin (2 * n) ⊕ Fin (2 * n)) => (rootReal j : ℂ))
      · exact Complex.ofReal_injective.comp hrootReal
      · exact hroot
      · have hdeg := scaledDiff_natDegree_le U V hU hV
        simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
        omega
    let Q : Polynomial ℝ := U * V.comp (-X) - U.comp (-X) * V
    have hscaled : scaledDiff U V =
        (Q.map (algebraMap ℝ ℂ)).comp (Polynomial.C Complex.I * X) := by
      dsimp only [scaledDiff, Q]
      simp [Polynomial.map_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.comp_assoc] <;> ring
    have hQcomp : (Q.map (algebraMap ℝ ℂ)).comp
        (Polynomial.C Complex.I * X) = 0 := by rw [← hscaled, hDzero]
    have hQmap : Q.map (algebraMap ℝ ℂ) = 0 := by
      apply (Polynomial.comp_C_mul_X_eq_zero_iff (p := Q.map (algebraMap ℝ ℂ))
        (r := Complex.I) (by simpa using Complex.I_ne_zero)).mp
      exact hQcomp
    have hQ : Q = 0 := by
      apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
      simpa using hQmap
    have hhalf : U * V.comp (-X) = U.comp (-X) * V := sub_eq_zero.mp hQ
    obtain ⟨hp, E, F, hUfac, hVfac, hcop⟩ := halfTurn_kernel U V hhalf
    have hU0 : U ≠ 0 := hlin.ne_zero 0
    have hV0 : V ≠ 0 := hlin.ne_zero 1
    have hhp0 : hp ≠ 0 := by
      intro hzero
      apply hU0
      rw [hUfac, hzero, zero_mul]
    have hE0 : E ≠ 0 := by
      intro hzero
      apply hU0
      rw [hUfac, hzero, zero_comp, mul_zero]
    have hF0 : F ≠ 0 := by
      intro hzero
      apply hV0
      rw [hVfac, hzero, zero_comp, mul_zero]
    have hcomp_sq_ne_zero (P : Polynomial ℝ) (hP : P ≠ 0) :
        P.comp (X ^ 2) ≠ 0 := by
      intro hc
      rcases Polynomial.comp_eq_zero_iff.mp hc with hp0 | hconst
      · exact hP hp0
      · have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff 2) hconst.2
        norm_num at hcoeff
    have hEcomp0 : E.comp (X ^ 2) ≠ 0 := hcomp_sq_ne_zero E hE0
    have hFcomp0 : F.comp (X ^ 2) ≠ 0 := hcomp_sq_ne_zero F hF0
    have hUdeg : U.natDegree = hp.natDegree + 2 * E.natDegree := by
      rw [hUfac, Polynomial.natDegree_mul'
        (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hhp0)
          (Polynomial.leadingCoeff_ne_zero.mpr hEcomp0)), Polynomial.natDegree_comp]
      simp
      omega
    have hVdeg : V.natDegree = hp.natDegree + 2 * F.natDegree := by
      rw [hVfac, Polynomial.natDegree_mul'
        (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hhp0)
          (Polynomial.leadingCoeff_ne_zero.mpr hFcomp0)), Polynomial.natDegree_comp]
      simp
      omega
    let k := max E.natDegree F.natDegree
    have hbudget : hp.natDegree + 2 * k ≤ 2 * n := by
      dsimp only [k]
      rcases max_cases E.natDegree F.natDegree with hk | hk <;> rw [hk.1] <;> omega
    have hEF : LinearIndependent ℝ ![E, F] := by
      rw [LinearIndependent.pair_iff] at hlin ⊢
      intro a b hab
      have hmul := congrArg (fun P : Polynomial ℝ => hp * P.comp (X ^ 2)) hab
      apply hlin a b
      rw [hUfac, hVfac]
      simpa [Polynomial.smul_eq_C_mul, mul_add, mul_comm, mul_left_comm,
        mul_assoc] using hmul
    have hkpos : 1 ≤ k := max_natDegree_pos_of_linearIndependent E F hEF
    have hzblock (j : Fin (2 * n - 2)) : Delta (z j) U V = 0 := by
      have h := hall (Fin.cast castEq.symm (Fin.natAdd (2 * n) j))
      simpa [H, H₀] using h
    let eaten : Finset (Fin (2 * n - 2)) :=
      Finset.univ.filter fun j => evalC (z j) hp = 0
    let live : Finset (Fin (2 * n - 2)) :=
      Finset.univ.filter fun j => evalC (z j) hp ≠ 0
    have hpairs : 2 * eaten.card ≤ hp.natDegree := by
      by_contra hcard
      let rootPair : eaten ⊕ eaten → ℂ
        | Sum.inl j => z j.1
        | Sum.inr j => starRingEnd ℂ (z j.1)
      have hrootPair : Function.Injective rootPair := by
        intro a b hab
        rcases a with a | a <;> rcases b with b | b
        · have hval : a.1 = b.1 := by
            change z a.1 = z b.1 at hab
            by_contra hne
            exact (hdisj a.1 b.1 hne).1 hab
          exact congrArg Sum.inl (Subtype.ext hval)
        · exfalso
          change z a.1 = starRingEnd ℂ (z b.1) at hab
          by_cases heq : a.1 = b.1
          · rw [← heq] at hab
            exact hzim a.1 (Complex.conj_eq_iff_im.mp hab.symm)
          · exact (hdisj a.1 b.1 heq).2 hab
        · exfalso
          change starRingEnd ℂ (z a.1) = z b.1 at hab
          by_cases heq : a.1 = b.1
          · rw [← heq] at hab
            exact hzim a.1 (Complex.conj_eq_iff_im.mp hab)
          · exact (hdisj b.1 a.1 (Ne.symm heq)).2 hab.symm
        · have hval : a.1 = b.1 := by
            change starRingEnd ℂ (z a.1) = starRingEnd ℂ (z b.1) at hab
            by_contra hne
            have hzval : z a.1 = z b.1 := (starRingEnd ℂ).injective hab
            exact (hdisj a.1 b.1 hne).1 hzval
          exact congrArg Sum.inr (Subtype.ext hval)
      have hrootPairZero (j : eaten ⊕ eaten) :
          (hp.map (algebraMap ℝ ℂ)).eval (rootPair j) = 0 := by
        rcases j with j | j
        · have hj : (j : Fin (2 * n - 2)) ∈
              Finset.univ.filter (fun i => evalC (z i) hp = 0) := j.property
          have hzj : evalC (z j.1) hp = 0 := by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
          simpa [rootPair, evalC, Polynomial.aeval_def] using hzj
        · have hj : (j : Fin (2 * n - 2)) ∈
              Finset.univ.filter (fun i => evalC (z i) hp = 0) := j.property
          have hzj : evalC (z j.1) hp = 0 := by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
          change evalC (starRingEnd ℂ (z j.1)) hp = 0
          rw [evalC_conj, hzj, map_zero]
      have hmapzero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
        (hp.map (algebraMap ℝ ℂ)) hrootPair hrootPairZero (by
          rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
          simp only [Fintype.card_sum, Fintype.card_coe]
          omega)
      have : hp = 0 := by
        apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
        simpa using hmapzero
      exact hhp0 this
    have hpartition : eaten.card + live.card = 2 * n - 2 := by
      simpa only [eaten, live, Finset.card_univ, Fintype.card_fin] using
        (Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * n - 2))))
          (fun j => evalC (z j) hp = 0))
    have hliveDelta (j : Fin (2 * n - 2)) (hj : j ∈ live) :
        Delta (W j) E F = 0 := by
      have h := hzblock j
      rw [hUfac, hVfac, delta_sq_factor, hz j] at h
      have hne : evalC (z j) hp ≠ 0 := by simpa [live] using hj
      exact (mul_eq_zero.mp h).resolve_left ((Complex.normSq_eq_zero.not).mpr hne)
    by_cases hkn : k = n
    · have heaten0 : eaten = ∅ := by
        apply Finset.card_eq_zero.mp
        omega
      have hallLive (j : Fin (2 * n - 2)) : j ∈ live := by
        have hne : evalC (z j) hp ≠ 0 := by
          intro hz0
          have : j ∈ eaten := by simp [eaten, hz0]
          simpa [heaten0] using this
        simpa [live] using hne
      exact (hW.1.2.2 E F (by dsimp only [k] at hkn; omega)
        (by dsimp only [k] at hkn; omega)
        (fun j => hliveDelta j (hallLive j))) hEF
    · have hklt : k < n := by omega
      have hliveCard : 2 * k - 1 ≤ live.card := by omega
      obtain ⟨I, hIlive, hIcard⟩ := Finset.exists_subset_card_eq hliveCard
      have hEFc := linearIndependent_map_real' E F hEF
      exact (hW.2 k hkpos hklt I hIcard
        (E.map (algebraMap ℝ ℂ)) (F.map (algebraMap ℝ ℂ))
        (Polynomial.natDegree_map_le.trans (le_max_left _ _))
        (Polynomial.natDegree_map_le.trans (le_max_right _ _))
        (fun j hj => deltaC_map_real_eq_zero (W j) E F
          (hliveDelta j (hIlive hj)))) hEFc

end PhaseRetrieval
