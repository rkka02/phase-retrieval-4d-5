/-
Zero-flip normal form and the half-turn kernel.
blueprint: lem:zeroflip, lem:bpf, lem:base_locus. Proof sources: paper §2, §4.
Fully provable (polynomial arithmetic over a field; no axioms).
-/
import PhaseRetrieval.Defs

open Polynomial

namespace PhaseRetrieval

noncomputable section

/-! ### Elementary facts about coefficient conjugation -/

@[simp] private lemma mirror_zero : mirror (0 : Polynomial ℂ) = 0 := by
  simp [mirror]

@[simp] private lemma mirror_one : mirror (1 : Polynomial ℂ) = 1 := by
  simp [mirror]

@[simp] private lemma mirror_C (z : ℂ) : mirror (C z) = C (starRingEnd ℂ z) := by
  simp [mirror]

@[simp] private lemma mirror_mul (p q : Polynomial ℂ) :
    mirror (p * q) = mirror p * mirror q := by
  simp [mirror]

@[simp] private lemma mirror_mirror (p : Polynomial ℂ) : mirror (mirror p) = p := by
  ext k
  simp [mirror]

@[simp] private lemma natDegree_mirror (p : Polynomial ℂ) :
    (mirror p).natDegree = p.natDegree := by
  exact Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective p

private lemma mirror_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) : mirror p ≠ 0 := by
  intro h
  have := congrArg mirror h
  rw [mirror_mirror, mirror_zero] at this
  exact hp this

/-! ### Zero flip -/

/-- Zero-flip normal form (blueprint `lem:zeroflip`): if `f f# = g g#` for
polynomials of degree ≤ n, then `f = h·u`, `g = ω·h·u#` with `|ω| = 1` and
`deg h + deg u ≤ n`. -/
theorem zeroFlip {n : ℕ} (f g : Polynomial ℂ)
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (h : f * mirror f = g * mirror g) :
    ∃ (hp u : Polynomial ℂ) (ω : ℂ), ‖ω‖ = 1 ∧
      f = hp * u ∧ g = Polynomial.C ω * (hp * mirror u) ∧
      hp.natDegree + u.natDegree ≤ n := by
  by_cases hf0 : f = 0
  · have hg0 : g = 0 := by
      have hprod : g * mirror g = 0 := by simpa [hf0] using h.symm
      rcases mul_eq_zero.mp hprod with hg0 | hmg0
      · exact hg0
      · have := congrArg mirror hmg0
        simpa using this
    refine ⟨0, 0, 1, ?_⟩
    simp [hf0, hg0]
  have hg0 : g ≠ 0 := by
    intro hgzero
    have hprod : f * mirror f = 0 := by simpa [hgzero] using h
    rcases mul_eq_zero.mp hprod with hfzero | hmfzero
    · exact hf0 hfzero
    · exact (mirror_ne_zero hf0) hmfzero
  let hp : Polynomial ℂ := GCDMonoid.gcd f g
  let u : Polynomial ℂ := f / hp
  let v : Polynomial ℂ := g / hp
  have hhp0 : hp ≠ 0 := by
    exact gcd_ne_zero_of_left hf0
  have hu0 : u ≠ 0 := by
    exact left_div_gcd_ne_zero hf0
  have hv0 : v ≠ 0 := by
    exact right_div_gcd_ne_zero hg0
  have hfu : hp * u = f := by
    exact EuclideanDomain.mul_div_cancel' hhp0 (GCDMonoid.gcd_dvd_left f g)
  have hgv : hp * v = g := by
    exact EuclideanDomain.mul_div_cancel' hhp0 (GCDMonoid.gcd_dvd_right f g)
  have huv : u * mirror u = v * mirror v := by
    apply mul_left_cancel₀ (mul_ne_zero hhp0 (mirror_ne_zero hhp0))
    calc
      (hp * mirror hp) * (u * mirror u) = f * mirror f := by
        rw [← hfu]
        simp only [mirror_mul]
        ring
      _ = g * mirror g := h
      _ = (hp * mirror hp) * (v * mirror v) := by
        rw [← hgv]
        simp only [mirror_mul]
        ring
  have hcop : IsCoprime u v := by
    exact isCoprime_div_gcd_div_gcd hg0
  have hu_dvd_mirror_v : u ∣ mirror v := by
    apply hcop.dvd_of_dvd_mul_left
    rw [← huv]
    exact dvd_mul_right u (mirror u)
  have hv_dvd_mirror_u : v ∣ mirror u := by
    apply hcop.symm.dvd_of_dvd_mul_left
    rw [huv]
    exact dvd_mul_right v (mirror v)
  have hdeg_uv : u.natDegree = v.natDegree := by
    apply le_antisymm
    · simpa using Polynomial.natDegree_le_of_dvd hu_dvd_mirror_v (mirror_ne_zero hv0)
    · simpa using Polynomial.natDegree_le_of_dvd hv_dvd_mirror_u (mirror_ne_zero hu0)
  obtain ⟨q, hq⟩ := hv_dvd_mirror_u
  have hq0 : q ≠ 0 := by
    intro hqzero
    rw [hqzero, mul_zero] at hq
    exact mirror_ne_zero hu0 hq
  have hqdeg : q.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hq
    rw [natDegree_mirror, Polynomial.natDegree_mul hv0 hq0, hdeg_uv] at hdeg
    omega
  let c : ℂ := q.coeff 0
  have hqC : q = C c := by
    exact Polynomial.eq_C_of_natDegree_eq_zero hqdeg
  have hc0 : c ≠ 0 := by
    intro hc
    apply hq0
    simpa [hqC, c, hc]
  let ω : ℂ := c⁻¹
  have hvform : v = C ω * mirror u := by
    calc
      v = C (c⁻¹ * c) * v := by simp [hc0]
      _ = C c⁻¹ * (v * C c) := by rw [Polynomial.C_mul]; ring
      _ = C c⁻¹ * mirror u := by rw [← hqC, hq]
      _ = C ω * mirror u := rfl
  have hmirror_v : mirror v = C (starRingEnd ℂ ω) * u := by
    rw [hvform]
    simp [mul_comm]
  have hnormSq : ω * starRingEnd ℂ ω = 1 := by
    have hnonzero : u * mirror u ≠ 0 := mul_ne_zero hu0 (mirror_ne_zero hu0)
    have hpoly : (u * mirror u) * 1 =
        (u * mirror u) * C (ω * starRingEnd ℂ ω) := by
      calc
        (u * mirror u) * 1 = u * mirror u := by simp
        _ = v * mirror v := huv
        _ = (u * mirror u) * C (ω * starRingEnd ℂ ω) := by
          rw [hmirror_v, hvform, Polynomial.C_mul]
          ring
    have hone := mul_left_cancel₀ hnonzero hpoly
    exact Polynomial.C_injective (by simpa using hone.symm)
  have hω : ‖ω‖ = 1 := by
    have hsquare : ‖ω‖ ^ 2 = 1 := by
      have hnormSq' : Complex.normSq ω = 1 := by
        apply Complex.ofReal_injective
        simpa [Complex.mul_conj] using hnormSq
      simpa [Complex.normSq_eq_norm_sq] using hnormSq'
    nlinarith [norm_nonneg ω]
  refine ⟨hp, u, ω, hω, hfu.symm, ?_, ?_⟩
  · calc
      g = hp * v := hgv.symm
      _ = C ω * (hp * mirror u) := by rw [hvform]; ring
  · rw [← hfu, Polynomial.natDegree_mul hhp0 hu0] at hf
    exact hf

/-! ### The secant family has no base point -/

lemma evalC_conj (z : ℂ) (p : Polynomial ℝ) :
    evalC (starRingEnd ℂ z) p = starRingEnd ℂ (evalC z p) := by
  rw [show evalC (starRingEnd ℂ z) p =
      Polynomial.aeval (starRingEnd ℂ z) p by
    rw [evalC, Polynomial.aeval_def, Polynomial.aeval_def,
      Polynomial.eval₂_map]
    rfl]
  rw [show evalC z p = Polynomial.aeval z p by
    rw [evalC, Polynomial.aeval_def, Polynomial.aeval_def,
      Polynomial.eval₂_map]
    rfl]
  exact Polynomial.aeval_conj p z

private lemma secant_exchange {z : ℂ} {U V : Polynomial ℝ}
    (hz : Delta z U V = 0) :
    evalC z U * evalC (starRingEnd ℂ z) V =
      evalC (starRingEnd ℂ z) U * evalC z V := by
  let w := evalC z U * evalC (starRingEnd ℂ z) V
  have hwim : w.im = 0 := by simpa [w, Delta] using hz
  have hw : starRingEnd ℂ w = w := Complex.conj_eq_iff_im.mpr hwim
  calc
    evalC z U * evalC (starRingEnd ℂ z) V = w := rfl
    _ = starRingEnd ℂ w := hw.symm
    _ = evalC (starRingEnd ℂ z) U * evalC z V := by
      simp [w, evalC_conj, mul_comm]

private lemma eval_map_real (z : ℂ) (p : Polynomial ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval z = evalC z p := by
  simp [evalC, Polynomial.aeval_def]

private lemma horizontal_identity (U V : Polynomial ℝ)
    (h : ∀ z : ℂ, z.im ≠ 0 → Delta z U V = 0) :
    Polynomial.taylor Complex.I (U.map (algebraMap ℝ ℂ)) *
        Polynomial.taylor (-Complex.I) (V.map (algebraMap ℝ ℂ)) =
      Polynomial.taylor (-Complex.I) (U.map (algebraMap ℝ ℂ)) *
        Polynomial.taylor Complex.I (V.map (algebraMap ℝ ℂ)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
  rintro z ⟨x, rfl⟩
  simp only [Set.mem_setOf_eq]
  simp only [Polynomial.eval_mul, Polynomial.taylor_eval, eval_map_real]
  have him : (((x : ℂ) + Complex.I).im) ≠ 0 := by simp
  have hex := secant_exchange (h ((x : ℂ) + Complex.I) him)
  simpa using hex

private lemma horizontal_identityC (U V : Polynomial ℂ)
    (h : ∀ z : ℂ, z.im ≠ 0 → DeltaC z U V = 0) :
    Polynomial.taylor Complex.I U * Polynomial.taylor (-Complex.I) V =
      Polynomial.taylor (-Complex.I) U * Polynomial.taylor Complex.I V := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
  rintro z ⟨x, rfl⟩
  simp only [Set.mem_setOf_eq, Polynomial.eval_mul, Polynomial.taylor_eval]
  have him : (((x : ℂ) + Complex.I).im) ≠ 0 := by simp
  have hz := h ((x : ℂ) + Complex.I) him
  rw [DeltaC, sub_eq_zero] at hz
  simpa [Polynomial.aeval_def] using hz

private lemma eq_C_of_nonzero_period {p : Polynomial ℂ} {a : ℂ}
    (ha : a ≠ 0) (hper : Polynomial.taylor a p = p) :
    p = C (p.eval 0) := by
  apply Polynomial.eq_of_infinite_eval_eq
  let e : ℕ → ℂ := fun n => (n : ℂ) * a
  have heinj : Function.Injective e := by
    intro m n hmn
    change (m : ℂ) * a = (n : ℂ) * a at hmn
    apply Nat.cast_injective (R := ℂ)
    exact mul_right_cancel₀ ha hmn
  refine (Set.infinite_range_of_injective heinj).mono ?_
  rintro z ⟨n, rfl⟩
  simp only [Set.mem_setOf_eq, Polynomial.eval_C]
  induction n with
  | zero => simp [e]
  | succ n ih =>
      have hstep := congrArg (fun q : Polynomial ℂ => q.eval ((n : ℂ) * a)) hper
      rw [Polynomial.taylor_eval] at hstep
      simpa [e, Nat.cast_add, add_mul] using hstep.trans ih

private lemma constant_of_opposite_taylor (p : Polynomial ℂ)
    (h : Polynomial.taylor Complex.I p = Polynomial.taylor (-Complex.I) p) :
    p.natDegree = 0 := by
  have hper : Polynomial.taylor (Complex.I + Complex.I) p = p := by
    have h' := congrArg (Polynomial.taylor Complex.I) h
    simpa [Polynomial.taylor_taylor] using h'
  have hperiod0 : Complex.I + Complex.I ≠ 0 := by
    intro hz
    have := congrArg Complex.im hz
    norm_num at this
  have hpC := eq_C_of_nonzero_period hperiod0 hper
  rw [hpC]
  exact Polynomial.natDegree_C _

/-- Base-point freeness (blueprint `lem:bpf`): a pair killing `Δ_z` for *all*
non-real `z` is dependent. Core step: the two-variable identity
`U(z)V(w) = U(w)V(z)`. -/
theorem delta_eq_zero_forall_dependent (U V : Polynomial ℝ)
    (h : ∀ z : ℂ, z.im ≠ 0 → Delta z U V = 0) :
    ¬ LinearIndependent ℝ ![U, V] := by
  by_cases hU0 : U = 0
  · intro hli
    have hz := hli.eq_zero_of_pair (s := 1) (t := 0) (by simp [hU0])
    exact one_ne_zero hz.1
  by_cases hV0 : V = 0
  · intro hli
    have hz := hli.eq_zero_of_pair (s := 0) (t := 1) (by simp [hV0])
    exact one_ne_zero hz.2
  let hp : Polynomial ℝ := GCDMonoid.gcd U V
  let A : Polynomial ℝ := U / hp
  let B : Polynomial ℝ := V / hp
  have hhp0 : hp ≠ 0 := gcd_ne_zero_of_left hU0
  have hA0 : A ≠ 0 := left_div_gcd_ne_zero hU0
  have hB0 : B ≠ 0 := right_div_gcd_ne_zero hV0
  have hUA : hp * A = U :=
    EuclideanDomain.mul_div_cancel' hhp0 (GCDMonoid.gcd_dvd_left U V)
  have hVB : hp * B = V :=
    EuclideanDomain.mul_div_cancel' hhp0 (GCDMonoid.gcd_dvd_right U V)
  have hcop : IsCoprime A B := isCoprime_div_gcd_div_gcd hV0
  have hhor := horizontal_identity U V h
  let hpC := hp.map (algebraMap ℝ ℂ)
  let AC := A.map (algebraMap ℝ ℂ)
  let BC := B.map (algebraMap ℝ ℂ)
  have hhpC0 : hpC ≠ 0 := by
    exact (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hhp0
  have hred : Polynomial.taylor Complex.I AC * Polynomial.taylor (-Complex.I) BC =
      Polynomial.taylor (-Complex.I) AC * Polynomial.taylor Complex.I BC := by
    have hfac :
        (Polynomial.taylor Complex.I hpC * Polynomial.taylor (-Complex.I) hpC) *
            (Polynomial.taylor Complex.I AC * Polynomial.taylor (-Complex.I) BC) =
          (Polynomial.taylor Complex.I hpC * Polynomial.taylor (-Complex.I) hpC) *
            (Polynomial.taylor (-Complex.I) AC * Polynomial.taylor Complex.I BC) := by
      calc
        _ = Polynomial.taylor Complex.I (U.map (algebraMap ℝ ℂ)) *
              Polynomial.taylor (-Complex.I) (V.map (algebraMap ℝ ℂ)) := by
              rw [← hUA, ← hVB]
              simp only [Polynomial.map_mul, Polynomial.taylor_mul, hpC, AC, BC]
              ring
        _ = _ := hhor
        _ = _ := by
              rw [← hUA, ← hVB]
              simp only [Polynomial.map_mul, Polynomial.taylor_mul, hpC, AC, BC]
              ring
    exact mul_left_cancel₀
      (mul_ne_zero ((Polynomial.taylor_eq_zero Complex.I hpC).not.mpr hhpC0)
        ((Polynomial.taylor_eq_zero (-Complex.I) hpC).not.mpr hhpC0)) hfac
  have hcopC : IsCoprime AC BC := by
    simpa [AC, BC, Polynomial.coe_mapRingHom] using
      hcop.map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
  have hcopPlus : IsCoprime (Polynomial.taylor Complex.I AC)
      (Polynomial.taylor Complex.I BC) := by
    simpa using hcopC.map (Polynomial.taylorAlgHom Complex.I).toRingHom
  have hAdiv : Polynomial.taylor Complex.I AC ∣ Polynomial.taylor (-Complex.I) AC := by
    apply hcopPlus.dvd_of_dvd_mul_left
    rw [mul_comm, ← hred]
    exact dvd_mul_right _ _
  have hAtaylor : Polynomial.taylor Complex.I AC = Polynomial.taylor (-Complex.I) AC := by
    exact Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff hAdiv (by simp) (by simp)
  have hBdiv : Polynomial.taylor Complex.I BC ∣ Polynomial.taylor (-Complex.I) BC := by
    apply hcopPlus.symm.dvd_of_dvd_mul_left
    rw [hred, mul_comm]
    exact dvd_mul_right _ _
  have hBtaylor : Polynomial.taylor Complex.I BC = Polynomial.taylor (-Complex.I) BC := by
    exact Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff hBdiv (by simp) (by simp)
  have hAdegC : AC.natDegree = 0 := constant_of_opposite_taylor AC hAtaylor
  have hBdegC : BC.natDegree = 0 := constant_of_opposite_taylor BC hBtaylor
  have hAdeg : A.natDegree = 0 := by
    simpa [AC, Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective A] using hAdegC
  have hBdeg : B.natDegree = 0 := by
    simpa [BC, Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective B] using hBdegC
  let a : ℝ := A.coeff 0
  let b : ℝ := B.coeff 0
  have hAC : A = C a := Polynomial.eq_C_of_natDegree_eq_zero hAdeg
  have hBC : B = C b := Polynomial.eq_C_of_natDegree_eq_zero hBdeg
  have ha0 : a ≠ 0 := by
    intro ha
    apply hA0
    simpa [hAC, a, ha]
  intro hli
  have hrel : b • U + (-a) • V = 0 := by
    rw [← hUA, ← hVB, hAC, hBC]
    simp only [smul_eq_C_mul, Polynomial.C_neg]
    ring
  have hz := hli.eq_zero_of_pair hrel
  exact ha0 (neg_eq_zero.mp hz.2)

/-- Complex base-point freeness (the complex form of blueprint `lem:bpf`): if the
complex secant form vanishes at every non-real point, then the two polynomials are
linearly dependent over `ℂ`. -/
theorem deltaC_eq_zero_forall_dependent (U V : Polynomial ℂ)
    (h : ∀ z : ℂ, z.im ≠ 0 → DeltaC z U V = 0) :
    ¬ LinearIndependent ℂ ![U, V] := by
  by_cases hU0 : U = 0
  · intro hli
    have hz := hli.eq_zero_of_pair (s := 1) (t := 0) (by simp [hU0])
    exact one_ne_zero hz.1
  by_cases hV0 : V = 0
  · intro hli
    have hz := hli.eq_zero_of_pair (s := 0) (t := 1) (by simp [hV0])
    exact one_ne_zero hz.2
  let hp : Polynomial ℂ := GCDMonoid.gcd U V
  let A : Polynomial ℂ := U / hp
  let B : Polynomial ℂ := V / hp
  have hhp0 : hp ≠ 0 := gcd_ne_zero_of_left hU0
  have hA0 : A ≠ 0 := left_div_gcd_ne_zero hU0
  have hB0 : B ≠ 0 := right_div_gcd_ne_zero hV0
  have hUA : hp * A = U :=
    EuclideanDomain.mul_div_cancel' hhp0 (GCDMonoid.gcd_dvd_left U V)
  have hVB : hp * B = V :=
    EuclideanDomain.mul_div_cancel' hhp0 (GCDMonoid.gcd_dvd_right U V)
  have hcop : IsCoprime A B := isCoprime_div_gcd_div_gcd hV0
  have hhor := horizontal_identityC U V h
  have hred : Polynomial.taylor Complex.I A * Polynomial.taylor (-Complex.I) B =
      Polynomial.taylor (-Complex.I) A * Polynomial.taylor Complex.I B := by
    have hfac :
        (Polynomial.taylor Complex.I hp * Polynomial.taylor (-Complex.I) hp) *
            (Polynomial.taylor Complex.I A * Polynomial.taylor (-Complex.I) B) =
          (Polynomial.taylor Complex.I hp * Polynomial.taylor (-Complex.I) hp) *
            (Polynomial.taylor (-Complex.I) A * Polynomial.taylor Complex.I B) := by
      calc
        _ = Polynomial.taylor Complex.I U * Polynomial.taylor (-Complex.I) V := by
              rw [← hUA, ← hVB]
              simp only [Polynomial.taylor_mul]
              ring
        _ = _ := hhor
        _ = _ := by
              rw [← hUA, ← hVB]
              simp only [Polynomial.taylor_mul]
              ring
    exact mul_left_cancel₀
      (mul_ne_zero ((Polynomial.taylor_eq_zero Complex.I hp).not.mpr hhp0)
        ((Polynomial.taylor_eq_zero (-Complex.I) hp).not.mpr hhp0)) hfac
  have hcopPlus : IsCoprime (Polynomial.taylor Complex.I A)
      (Polynomial.taylor Complex.I B) := by
    simpa using hcop.map (Polynomial.taylorAlgHom Complex.I).toRingHom
  have hAdiv : Polynomial.taylor Complex.I A ∣ Polynomial.taylor (-Complex.I) A := by
    apply hcopPlus.dvd_of_dvd_mul_left
    rw [mul_comm, ← hred]
    exact dvd_mul_right _ _
  have hAtaylor : Polynomial.taylor Complex.I A = Polynomial.taylor (-Complex.I) A := by
    exact Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff hAdiv (by simp) (by simp)
  have hBdiv : Polynomial.taylor Complex.I B ∣ Polynomial.taylor (-Complex.I) B := by
    apply hcopPlus.symm.dvd_of_dvd_mul_left
    rw [hred, mul_comm]
    exact dvd_mul_right _ _
  have hBtaylor : Polynomial.taylor Complex.I B = Polynomial.taylor (-Complex.I) B := by
    exact Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff hBdiv (by simp) (by simp)
  have hAdeg : A.natDegree = 0 := constant_of_opposite_taylor A hAtaylor
  have hBdeg : B.natDegree = 0 := constant_of_opposite_taylor B hBtaylor
  let a : ℂ := A.coeff 0
  let b : ℂ := B.coeff 0
  have hAC : A = C a := Polynomial.eq_C_of_natDegree_eq_zero hAdeg
  have hBC : B = C b := Polynomial.eq_C_of_natDegree_eq_zero hBdeg
  have ha0 : a ≠ 0 := by
    intro ha
    apply hA0
    simpa [hAC, a, ha]
  intro hli
  have hrel : b • U + (-a) • V = 0 := by
    rw [← hUA, ← hVB, hAC, hBC]
    simp only [smul_eq_C_mul, Polynomial.C_neg]
    ring
  have hz := hli.eq_zero_of_pair hrel
  exact ha0 (neg_eq_zero.mp hz.2)

/-! ### Half-turn factorization -/

lemma coeff_comp_neg_X (p : Polynomial ℝ) (n : ℕ) :
    (p.comp (-X)).coeff n = (-1 : ℝ) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | monomial k r =>
      have hcomp : (Polynomial.monomial k r).comp (-X) =
          Polynomial.monomial k ((-1 : ℝ) ^ k * r) := by
        rw [Polynomial.monomial_comp, neg_pow]
        rw [show (-1 : Polynomial ℝ) = C (-1 : ℝ) by simp, ← Polynomial.C_pow]
        rw [← mul_assoc, ← Polynomial.C_mul, mul_comm r,
          Polynomial.C_mul_X_pow_eq_monomial]
      rw [hcomp, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      by_cases hkn : k = n
      · subst k
        simp
      · simp [hkn]

lemma exists_comp_sq_of_comp_neg_eq_self (p : Polynomial ℝ)
    (h : p.comp (-X) = p) :
    ∃ E : Polynomial ℝ, p = E.comp (X ^ 2) := by
  refine ⟨Polynomial.contract 2 p, ?_⟩
  rw [← Polynomial.expand_eq_comp_X_pow]
  ext n
  rw [Polynomial.coeff_expand (by norm_num), Polynomial.coeff_contract (by norm_num)]
  by_cases hn : 2 ∣ n
  · rw [if_pos hn, Nat.div_mul_cancel hn]
  · rw [if_neg hn]
    have hc := congrArg (fun q : Polynomial ℝ => q.coeff n) h
    rw [coeff_comp_neg_X] at hc
    have hodd : Odd n := Nat.not_even_iff_odd.mp (fun heven => hn heven.two_dvd)
    rw [hodd.neg_one_pow] at hc
    linarith

/-- Half-turn kernel (blueprint `lem:base_locus`): real `U,V` satisfy
`U(t)V(−t) = U(−t)V(t)` identically iff `U = h·E(t²)`, `V = h·F(t²)` with
`h = gcd` and `E,F` coprime. Even/odd bookkeeping: both quotients are forced even. -/
theorem halfTurn_kernel (U V : Polynomial ℝ)
    (h : U * V.comp (-X) = U.comp (-X) * V) :
    ∃ (hp E F : Polynomial ℝ),
      U = hp * E.comp (X ^ 2) ∧ V = hp * F.comp (X ^ 2) ∧ IsCoprime E F := by
  by_cases hU0 : U = 0
  · refine ⟨V, 0, 1, ?_⟩
    simp [hU0, isCoprime_zero_left]
  by_cases hV0 : V = 0
  · refine ⟨U, 1, 0, ?_⟩
    simp [hV0, isCoprime_zero_right]
  let hp : Polynomial ℝ := GCDMonoid.gcd U V
  let A : Polynomial ℝ := U / hp
  let B : Polynomial ℝ := V / hp
  have hhp0 : hp ≠ 0 := gcd_ne_zero_of_left hU0
  have hA0 : A ≠ 0 := left_div_gcd_ne_zero hU0
  have hB0 : B ≠ 0 := right_div_gcd_ne_zero hV0
  have hUA : hp * A = U :=
    EuclideanDomain.mul_div_cancel' hhp0 (GCDMonoid.gcd_dvd_left U V)
  have hVB : hp * B = V :=
    EuclideanDomain.mul_div_cancel' hhp0 (GCDMonoid.gcd_dvd_right U V)
  have hcop : IsCoprime A B := isCoprime_div_gcd_div_gcd hV0
  have hred : A * B.comp (-X) = A.comp (-X) * B := by
    have hfac : (hp * hp.comp (-X)) * (A * B.comp (-X)) =
        (hp * hp.comp (-X)) * (A.comp (-X) * B) := by
      calc
        _ = U * V.comp (-X) := by rw [← hUA, ← hVB]; simp only [mul_comp_neg_X]; ring
        _ = U.comp (-X) * V := h
        _ = _ := by rw [← hUA, ← hVB]; simp only [mul_comp_neg_X]; ring
    exact mul_left_cancel₀
      (mul_ne_zero hhp0 ((Polynomial.comp_neg_X_eq_zero_iff).not.mpr hhp0)) hfac
  have hAdiv : A ∣ A.comp (-X) := by
    apply hcop.dvd_of_dvd_mul_left
    rw [mul_comm, ← hred]
    exact dvd_mul_right _ _
  have hAassoc : Associated A (A.comp (-X)) := by
    exact Polynomial.associated_of_dvd_of_natDegree_le hAdiv
      ((Polynomial.comp_neg_X_eq_zero_iff).not.mpr hA0) (by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg,
          Polynomial.natDegree_X, mul_one])
  obtain ⟨e, he⟩ := hAassoc
  let c : ℝ := (e : Polynomial ℝ).coeff 0
  have heC : (e : Polynomial ℝ) = C c := by
    exact Polynomial.eq_C_of_degree_eq_zero (Polynomial.degree_coe_units e)
  have hAneg : A.comp (-X) = A * C c := by
    simpa [heC] using he.symm
  have hBneg : B.comp (-X) = B * C c := by
    apply mul_left_cancel₀ hA0
    calc
      A * B.comp (-X) = A.comp (-X) * B := hred
      _ = A * (B * C c) := by rw [hAneg]; ring
  have hc2 : c * c = 1 := by
    have hpoly : A * C (c * c) = A := by
      calc
        A * C (c * c) = (A * C c) * C c := by rw [Polynomial.C_mul]; ring
        _ = (A.comp (-X)) * C c := by rw [hAneg]
        _ = (A * C c).comp (-X) := by simp [hAneg]
        _ = (A.comp (-X)).comp (-X) := by rw [hAneg]
        _ = A := Polynomial.comp_neg_X_comp_neg_X A
    have hC : C (c * c) = (1 : Polynomial ℝ) := by
      apply mul_left_cancel₀ hA0
      simpa using hpoly
    exact Polynomial.C_injective (by simpa using hC)
  have hc : c = 1 := by
    rcases mul_self_eq_one_iff.mp hc2 with hc | hc
    · exact hc
    · exfalso
      have hAcoeff : A.coeff 0 = 0 := by
        have h0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) hAneg
        rw [coeff_comp_neg_X] at h0
        simp [hc] at h0
        linarith
      have hBcoeff : B.coeff 0 = 0 := by
        have h0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) hBneg
        rw [coeff_comp_neg_X] at h0
        simp [hc] at h0
        linarith
      have hxunit : IsUnit (X : Polynomial ℝ) :=
        hcop.isUnit_of_dvd' (Polynomial.X_dvd_iff.mpr hAcoeff)
          (Polynomial.X_dvd_iff.mpr hBcoeff)
      exact Polynomial.not_isUnit_X hxunit
  have hAeven : A.comp (-X) = A := by simpa [hc] using hAneg
  have hBeven : B.comp (-X) = B := by simpa [hc] using hBneg
  obtain ⟨E, hE⟩ := exists_comp_sq_of_comp_neg_eq_self A hAeven
  obtain ⟨F, hF⟩ := exists_comp_sq_of_comp_neg_eq_self B hBeven
  have hEF : IsCoprime E F := by
    apply (Polynomial.isCoprime_expand (R := ℝ) (p := 2) (by norm_num)).mp
    simpa [Polynomial.expand_eq_comp_X_pow, hE, hF] using hcop
  refine ⟨hp, E, F, ?_, ?_, hEF⟩
  · rw [← hUA, hE]
  · rw [← hVB, hF]

/-- The common factor supplied by `halfTurn_kernel` may be chosen, up to a unit,
to be the polynomial gcd of `U` and `V`. -/
theorem halfTurn_kernel_gcd_associated (U V : Polynomial ℝ)
    (h : U * V.comp (-X) = U.comp (-X) * V) :
    ∃ (hp E F : Polynomial ℝ),
      U = hp * E.comp (X ^ 2) ∧ V = hp * F.comp (X ^ 2) ∧
        IsCoprime E F ∧ Associated hp (GCDMonoid.gcd U V) := by
  rcases halfTurn_kernel U V h with ⟨hp, E, F, hU, hV, hcop⟩
  have hcopComp : IsCoprime (E.comp (X ^ 2)) (F.comp (X ^ 2)) := by
    simpa [Polynomial.expand_eq_comp_X_pow] using
      (Polynomial.isCoprime_expand (R := ℝ) (p := 2) (by norm_num)).mpr hcop
  have hgcdUnit : IsUnit (GCDMonoid.gcd (E.comp (X ^ 2)) (F.comp (X ^ 2))) := by
    exact (_root_.gcd_isUnit_iff _ _).mpr hcopComp
  have hfactor : Associated (GCDMonoid.gcd U V)
      (hp * GCDMonoid.gcd (E.comp (X ^ 2)) (F.comp (X ^ 2))) := by
    rw [hU, hV]
    exact gcd_mul_left' hp (E.comp (X ^ 2)) (F.comp (X ^ 2))
  have hhp : Associated hp (GCDMonoid.gcd U V) :=
    (associated_mul_unit_right hp _ hgcdUnit).trans hfactor.symm
  exact ⟨hp, E, F, hU, hV, hcop, hhp⟩

end

end PhaseRetrieval
