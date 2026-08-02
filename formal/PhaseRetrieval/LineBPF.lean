/-
Base-point freeness on a non-resonant line (Campaign B, SC-2).

Paper source: Appendix A (`lem:linebpf`, one-line reduction).  The paper
states the lemma for `ζ²` not a root of unity; the proof only ever meets
orbits of length at most the degree bound, so the finite non-resonance
hypothesis `(ζ̄/ζ)^m ≠ 1 for 1 ≤ m ≤ k` suffices.  We formalize this
sharper (weaker-hypothesis) version; the paper's statement is the special
case.  NOTE: the handoff contract (EXTRACTION_CAMPAIGN.md §6 SC-2) stated
the lemma with only `0 < c < 1` (non-reality) — that version is FALSE
(counterexample: `ζ = e^{iπ/3}`, `U = X³`, `V = 1`), recorded in
DEVIATIONS.md; the present hypothesis matches the paper.

Everything here is for complex-coefficient pairs, which is what the strong
separator clause consumes.  No custom axioms.
-/
import PhaseRetrieval.Defs

open Polynomial

namespace PhaseRetrieval

noncomputable section

/-! ### Scaling the variable: `p(t) ↦ p(a·t)` -/

/-- Coefficientwise description of the variable scaling `p(t) ↦ p(a t)`. -/
lemma coeff_comp_C_mul_X (a : ℂ) (p : Polynomial ℂ) (j : ℕ) :
    (p.comp (Polynomial.C a * Polynomial.X)).coeff j = a ^ j * p.coeff j := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def,
    Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    simp [mul_comm]
  · intro e _ hej
    rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exfalso
      omega
    · rfl
  · intro h
    rw [Polynomial.notMem_support_iff.mp h]
    simp

/-- Scaling by `a` then by `b` is scaling by `b*a`. -/
lemma comp_C_mul_X_comp (a b : ℂ) (p : Polynomial ℂ) :
    (p.comp (Polynomial.C a * Polynomial.X)).comp
        (Polynomial.C b * Polynomial.X)
      = p.comp (Polynomial.C (a * b) * Polynomial.X) := by
  rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul]

@[simp] lemma comp_C_one_mul_X (p : Polynomial ℂ) :
    p.comp (Polynomial.C (1 : ℂ) * Polynomial.X) = p := by
  simp

/-- Scaling by a nonzero factor is injective on polynomials. -/
lemma comp_C_mul_X_eq_zero_iff {a : ℂ} (ha : a ≠ 0) (p : Polynomial ℂ) :
    p.comp (Polynomial.C a * Polynomial.X) = 0 ↔ p = 0 := by
  constructor
  · intro h
    have h2 := congrArg
      (fun q => q.comp (Polynomial.C a⁻¹ * Polynomial.X)) h
    simpa [comp_C_mul_X_comp, mul_inv_cancel₀ ha] using h2
  · intro h
    simp [h]

/-- Scaling preserves the degree (nonzero factor). -/
lemma natDegree_comp_C_mul_X {a : ℂ} (ha : a ≠ 0) (p : Polynomial ℂ) :
    (p.comp (Polynomial.C a * Polynomial.X)).natDegree = p.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X a ha, mul_one]

/-! ### Monomial rigidity under a non-resonant eigenrelation -/

/-- If a nonzero polynomial of degree at most `k` satisfies
`p(w t) = λ · p(t)` and no power `w^m` with `1 ≤ m ≤ k` equals one, then
`p` is a monomial.  This replaces the paper's root-multiset orbit argument
(`lem:linebpf`, Steps 5–7) by a coefficient computation. -/
theorem monomial_of_scale_eigen {p : Polynomial ℂ} {w lam : ℂ} {k : ℕ}
    (hw : w ≠ 0) (hp : p ≠ 0) (hdeg : p.natDegree ≤ k)
    (hres : ∀ m : ℕ, 0 < m → m ≤ k → w ^ m ≠ 1)
    (heig : p.comp (Polynomial.C w * Polynomial.X) = Polynomial.C lam * p) :
    p = Polynomial.C (p.leadingCoeff) * Polynomial.X ^ p.natDegree := by
  set n := p.natDegree with hn
  have hcoeff : ∀ j, w ^ j * p.coeff j = lam * p.coeff j := by
    intro j
    have h := congrArg (fun q => q.coeff j) heig
    simp only [coeff_comp_C_mul_X, Polynomial.coeff_C_mul] at h
    exact h
  have hlead : p.coeff n ≠ 0 := by
    simpa [hn] using Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlam : lam = w ^ n := by
    have h := hcoeff n
    exact (mul_right_cancel₀ hlead h).symm
  have hvanish : ∀ j, j ≠ n → p.coeff j = 0 := by
    intro j hjn
    by_contra hj
    have h := hcoeff j
    rw [hlam] at h
    have hpow : w ^ j = w ^ n := mul_right_cancel₀ hj h
    have hjlt : j < n := by
      rcases lt_or_gt_of_ne hjn with h' | h'
      · exact h'
      · exact absurd (Polynomial.coeff_eq_zero_of_natDegree_lt h') hj
    have hone : w ^ (n - j) = 1 := by
      have hdecomp : w ^ n = w ^ j * w ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hjlt)]
      apply mul_left_cancel₀ (pow_ne_zero j hw)
      rw [mul_one, ← hdecomp, hpow]
    exact hres (n - j) (Nat.sub_pos_of_lt hjlt)
      (le_trans (Nat.sub_le n j) hdeg) hone
  ext j
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hcond
  · rw [mul_one, hcond, hn]
    exact Polynomial.coeff_natDegree.symm
  · rw [hvanish j hcond, mul_zero]

/-! ### The eigenrelation from coprimality -/

/-- From the coprime two-scale identity, the first factor satisfies a
scaling eigenrelation with ratio `z'/z` (paper `lem:linebpf`, Steps 3–4). -/
theorem scale_eigen_of_coprime {A B : Polynomial ℂ} {z z' : ℂ}
    (hz : z ≠ 0) (hz' : z' ≠ 0)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hcop : IsCoprime A B)
    (hid : A.comp (Polynomial.C z * Polynomial.X)
            * B.comp (Polynomial.C z' * Polynomial.X)
        = A.comp (Polynomial.C z' * Polynomial.X)
            * B.comp (Polynomial.C z * Polynomial.X)) :
    ∃ lam : ℂ, lam ≠ 0 ∧
      A.comp (Polynomial.C (z' / z) * Polynomial.X) = Polynomial.C lam * A := by
  have hcop' : IsCoprime (A.comp (Polynomial.C z * Polynomial.X))
      (B.comp (Polynomial.C z * Polynomial.X)) := by
    have := IsCoprime.map hcop
      (Polynomial.eval₂RingHom Polynomial.C
        (Polynomial.C z * Polynomial.X))
    simpa [Polynomial.comp] using this
  have hdvd : A.comp (Polynomial.C z * Polynomial.X)
      ∣ A.comp (Polynomial.C z' * Polynomial.X) := by
    have h1 : A.comp (Polynomial.C z * Polynomial.X)
        ∣ A.comp (Polynomial.C z' * Polynomial.X)
            * B.comp (Polynomial.C z * Polynomial.X) :=
      hid ▸ Dvd.intro _ rfl
    exact hcop'.dvd_of_dvd_mul_right h1
  obtain ⟨q, hq⟩ := hdvd
  have hAz : A.comp (Polynomial.C z * Polynomial.X) ≠ 0 :=
    fun h => hA0 ((comp_C_mul_X_eq_zero_iff hz A).mp h)
  have hAz' : A.comp (Polynomial.C z' * Polynomial.X) ≠ 0 :=
    fun h => hA0 ((comp_C_mul_X_eq_zero_iff hz' A).mp h)
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    exact hAz' hq
  have hdeg : q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hAz hq0
    rw [← hq, natDegree_comp_C_mul_X hz' A, natDegree_comp_C_mul_X hz A]
      at hmul
    omega
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact hq0 hc.symm
  refine ⟨c, hc0, ?_⟩
  have hstep : A.comp (Polynomial.C z' * Polynomial.X)
      = Polynomial.C c * A.comp (Polynomial.C z * Polynomial.X) := by
    rw [hq, ← hc, mul_comm]
  have h2 := congrArg
    (fun r => r.comp (Polynomial.C z⁻¹ * Polynomial.X)) hstep
  simp only [Polynomial.mul_comp, Polynomial.C_comp] at h2
  rw [comp_C_mul_X_comp, comp_C_mul_X_comp,
    mul_inv_cancel₀ hz, comp_C_one_mul_X] at h2
  rw [div_eq_mul_inv]
  exact h2

/-! ### Base-point freeness on a non-resonant line -/

/-- **Line base-point freeness** (paper Appendix A, `lem:linebpf`; complex
coefficient version, finite non-resonance).  If `z ≠ 0`, no power
`(z̄/z)^m = 1` for `1 ≤ m ≤ k`, and the two-scale Wronskian identity holds
for polynomials of degree at most `k`, the pair is linearly dependent. -/
theorem line_bpf {z : ℂ} (hz : z ≠ 0) {k : ℕ}
    (hres : ∀ m : ℕ, 0 < m → m ≤ k →
      ((starRingEnd ℂ z) / z) ^ m ≠ 1)
    {U V : Polynomial ℂ} (hU : U.natDegree ≤ k) (hV : V.natDegree ≤ k)
    (hW : U.comp (Polynomial.C z * Polynomial.X)
            * V.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X)
        = U.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X)
            * V.comp (Polynomial.C z * Polynomial.X)) :
    ¬ LinearIndependent ℂ ![U, V] := by
  intro hlin
  have hU0 : U ≠ 0 := by
    have := hlin.ne_zero 0
    simpa using this
  have hV0 : V ≠ 0 := by
    have := hlin.ne_zero 1
    simpa using this
  have hzbar : (starRingEnd ℂ z) ≠ 0 := by
    simpa using hz
  -- gcd decomposition (pattern of `deltaC_eq_zero_forall_dependent`)
  set hp : Polynomial ℂ := GCDMonoid.gcd U V with hgdef
  set A : Polynomial ℂ := U / hp with hAdef
  set B : Polynomial ℂ := V / hp with hBdef
  have hhp0 : hp ≠ 0 := gcd_ne_zero_of_left hU0
  have hA0 : A ≠ 0 := left_div_gcd_ne_zero hU0
  have hB0 : B ≠ 0 := right_div_gcd_ne_zero hV0
  have hUA : hp * A = U :=
    EuclideanDomain.mul_div_cancel' hhp0 (GCDMonoid.gcd_dvd_left U V)
  have hVB : hp * B = V :=
    EuclideanDomain.mul_div_cancel' hhp0 (GCDMonoid.gcd_dvd_right U V)
  have hcop : IsCoprime A B := isCoprime_div_gcd_div_gcd hV0
  -- degree bounds descend to the coprime parts
  have hAdeg : A.natDegree ≤ k := by
    refine le_trans (Polynomial.natDegree_le_of_dvd ⟨hp, ?_⟩ hU0) hU
    rw [← hUA]
    ring
  have hBdeg : B.natDegree ≤ k := by
    refine le_trans (Polynomial.natDegree_le_of_dvd ⟨hp, ?_⟩ hV0) hV
    rw [← hVB]
    ring
  -- cancel the common factor in the two-scale identity
  have hred : A.comp (Polynomial.C z * Polynomial.X)
      * B.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X)
      = A.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X)
      * B.comp (Polynomial.C z * Polynomial.X) := by
    have hfac :
        (hp.comp (Polynomial.C z * Polynomial.X)
          * hp.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X))
        * (A.comp (Polynomial.C z * Polynomial.X)
          * B.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X))
        = (hp.comp (Polynomial.C z * Polynomial.X)
          * hp.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X))
        * (A.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X)
          * B.comp (Polynomial.C z * Polynomial.X)) := by
      calc
        _ = U.comp (Polynomial.C z * Polynomial.X)
            * V.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X) := by
              rw [← hUA, ← hVB]
              simp only [Polynomial.mul_comp]
              ring
        _ = _ := hW
        _ = _ := by
              rw [← hUA, ← hVB]
              simp only [Polynomial.mul_comp]
              ring
    exact mul_left_cancel₀
      (mul_ne_zero
        ((comp_C_mul_X_eq_zero_iff hz hp).not.mpr hhp0)
        ((comp_C_mul_X_eq_zero_iff hzbar hp).not.mpr hhp0)) hfac
  -- eigenrelations for both coprime parts
  obtain ⟨lamA, hlamA0, heigA⟩ :=
    scale_eigen_of_coprime hz hzbar hA0 hB0 hcop hred
  obtain ⟨lamB, hlamB0, heigB⟩ := by
    refine scale_eigen_of_coprime hz hzbar hB0 hA0 hcop.symm ?_
    calc B.comp (Polynomial.C z * Polynomial.X)
          * A.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X)
        = A.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X)
          * B.comp (Polynomial.C z * Polynomial.X) := by ring
      _ = A.comp (Polynomial.C z * Polynomial.X)
          * B.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X) :=
        hred.symm
      _ = B.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X)
          * A.comp (Polynomial.C z * Polynomial.X) := by ring
  have hwne : (starRingEnd ℂ z) / z ≠ 0 := div_ne_zero hzbar hz
  -- both parts are monomials
  have hAmon := monomial_of_scale_eigen hwne hA0 hAdeg hres heigA
  have hBmon := monomial_of_scale_eigen hwne hB0 hBdeg hres heigB
  set a : ℂ := A.leadingCoeff with hadef
  set b : ℂ := B.leadingCoeff with hbdef
  set pdeg : ℕ := A.natDegree with hpdeg
  set qdeg : ℕ := B.natDegree with hqdeg
  have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA0
  have hb0 : b ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB0
  -- coprimality kills the common `X` factor
  have hmin : pdeg = 0 ∨ qdeg = 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨hp1, hq1⟩ := hcon
    have hdvdA : Polynomial.X ∣ A := by
      rw [hAmon]
      exact Dvd.dvd.mul_left
        (dvd_pow_self Polynomial.X (by omega : pdeg ≠ 0)) _
    have hdvdB : Polynomial.X ∣ B := by
      rw [hBmon]
      exact Dvd.dvd.mul_left
        (dvd_pow_self Polynomial.X (by omega : qdeg ≠ 0)) _
    exact Polynomial.not_isUnit_X (hcop.isUnit_of_dvd' hdvdA hdvdB)
  -- the scalar endgame: the surviving exponent must be resonant, hence zero
  have hscalar : z ^ pdeg * (starRingEnd ℂ z) ^ qdeg
      = (starRingEnd ℂ z) ^ pdeg * z ^ qdeg := by
    have h := hred
    rw [hAmon, hBmon] at h
    have h1 := congrArg (fun r => r.eval 1) h
    simp only [Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
      mul_one] at h1
    have h2 : (a * b) * (z ^ pdeg * (starRingEnd ℂ z) ^ qdeg)
        = (a * b) * ((starRingEnd ℂ z) ^ pdeg * z ^ qdeg) := by
      linear_combination h1
    exact mul_left_cancel₀ (mul_ne_zero ha0 hb0) h2
  have hpq0 : pdeg = 0 ∧ qdeg = 0 := by
    rcases hmin with h0 | h0
    · rw [h0] at hscalar
      simp only [pow_zero, one_mul, mul_one] at hscalar
      -- z̄^q = z^q  ⟹  (z̄/z)^q = 1
      have hres' : ((starRingEnd ℂ z) / z) ^ qdeg = 1 := by
        rw [div_pow, hscalar, div_self (pow_ne_zero _ hz)]
      by_cases hq : qdeg = 0
      · exact ⟨h0, hq⟩
      · exact absurd hres'
          (hres qdeg (by omega) hBdeg)
    · rw [h0] at hscalar
      simp only [pow_zero, one_mul, mul_one] at hscalar
      have hres' : ((starRingEnd ℂ z) / z) ^ pdeg = 1 := by
        rw [div_pow, ← hscalar, div_self (pow_ne_zero _ hz)]
      by_cases hpz : pdeg = 0
      · exact ⟨hpz, h0⟩
      · exact absurd hres'
          (hres pdeg (by omega) hAdeg)
  -- constants ⟹ the original pair is dependent
  have hAC : A = Polynomial.C a := by
    rw [hAmon, hpq0.1]
    simp
  have hBC : B = Polynomial.C b := by
    rw [hBmon, hpq0.2]
    simp
  have hrel : b • U + (-a) • V = 0 := by
    rw [← hUA, ← hVB, hAC, hBC]
    simp only [smul_eq_C_mul, Polynomial.C_neg]
    ring
  have hz2 := hlin.eq_zero_of_pair hrel
  exact ha0 (neg_eq_zero.mp hz2.2)

/-- **Paper Appendix A, Lemma `lem:linebpf`, verbatim hypothesis.**  If
`ζ̄/ζ` is not a root of unity (for unimodular `ζ` this is exactly "`ζ²` is
not a root of unity", since `ζ̄/ζ = ζ⁻²`), the two-scale Wronskian identity
forces linear dependence.  Immediate from the finite-resonance version
`line_bpf`. -/
theorem line_bpf_of_not_rootOfUnity {z : ℂ} (hz : z ≠ 0) {k : ℕ}
    (hres : ∀ m : ℕ, 0 < m → ((starRingEnd ℂ z) / z) ^ m ≠ 1)
    {U V : Polynomial ℂ} (hU : U.natDegree ≤ k) (hV : V.natDegree ≤ k)
    (hW : U.comp (Polynomial.C z * Polynomial.X)
            * V.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X)
        = U.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X)
            * V.comp (Polynomial.C z * Polynomial.X)) :
    ¬ LinearIndependent ℂ ![U, V] :=
  line_bpf hz (fun m hm _ => hres m hm) hU hV hW

/-! ### The rotated Wronskian polynomial along a line -/

/-- The rotated Wronskian along the line through `z`
(paper Appendix A, `W_ζ`, without the `1/2i` normalization). -/
def Wline (z : ℂ) (U V : Polynomial ℂ) : Polynomial ℂ :=
  U.comp (Polynomial.C z * Polynomial.X)
    * V.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X)
  - U.comp (Polynomial.C (starRingEnd ℂ z) * Polynomial.X)
    * V.comp (Polynomial.C z * Polynomial.X)

/-- On real parameters the rotated Wronskian evaluates to the complex
secant form at the line point (paper: `Δ_{ζs}(U,V) = W_ζ(U,V)(s)`). -/
lemma Wline_eval_ofReal (z : ℂ) (U V : Polynomial ℂ) (t : ℝ) :
    (Wline z U V).eval (t : ℂ) = DeltaC (z * (t : ℂ)) U V := by
  have haeval : ∀ (x : ℂ) (p : Polynomial ℂ),
      Polynomial.aeval x p = p.eval x := fun x p => rfl
  simp only [Wline, DeltaC, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X, haeval,
    map_mul, Complex.conj_ofReal]

/-- The rotated Wronskian vanishes at the origin. -/
lemma Wline_eval_zero (z : ℂ) (U V : Polynomial ℂ) :
    (Wline z U V).eval 0 = 0 := by
  simp only [Wline, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X, mul_zero]
  ring

/-- Degree drop of the rotated Wronskian: the top (`2k`) coefficient
cancels (paper Appendix A, "three structural facts"). -/
lemma Wline_natDegree_lt {z : ℂ} {k : ℕ} (hk : 1 ≤ k)
    {U V : Polynomial ℂ} (hU : U.natDegree ≤ k) (hV : V.natDegree ≤ k) :
    (Wline z U V).natDegree < 2 * k := by
  have hcompU : ∀ w : ℂ,
      (U.comp (Polynomial.C w * Polynomial.X)).natDegree ≤ k := by
    intro w
    refine le_trans (Polynomial.natDegree_comp_le) ?_
    calc U.natDegree * (Polynomial.C w * Polynomial.X).natDegree
        ≤ U.natDegree * 1 := by
          apply Nat.mul_le_mul_left
          refine le_trans (Polynomial.natDegree_mul_le) ?_
          simp
      _ ≤ k := by simpa using hU
  have hcompV : ∀ w : ℂ,
      (V.comp (Polynomial.C w * Polynomial.X)).natDegree ≤ k := by
    intro w
    refine le_trans (Polynomial.natDegree_comp_le) ?_
    calc V.natDegree * (Polynomial.C w * Polynomial.X).natDegree
        ≤ V.natDegree * 1 := by
          apply Nat.mul_le_mul_left
          refine le_trans (Polynomial.natDegree_mul_le) ?_
          simp
      _ ≤ k := by simpa using hV
  have hle : (Wline z U V).natDegree ≤ 2 * k := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    apply max_le
    · refine le_trans (Polynomial.natDegree_mul_le) ?_
      have := hcompU z
      have := hcompV (starRingEnd ℂ z)
      omega
    · refine le_trans (Polynomial.natDegree_mul_le) ?_
      have := hcompU (starRingEnd ℂ z)
      have := hcompV z
      omega
  have hcoeff : (Wline z U V).coeff (2 * k) = 0 := by
    simp only [Wline, Polynomial.coeff_sub, Polynomial.coeff_mul,
      coeff_comp_C_mul_X]
    rw [sub_eq_zero]
    apply Finset.sum_congr rfl
    intro ij hij
    have hsum : ij.1 + ij.2 = 2 * k :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : k < ij.1
    · have hU0 : U.coeff ij.1 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hU hi)
      rw [hU0]
      ring
    · by_cases hj : k < ij.2
      · have hV0 : V.coeff ij.2 = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hV hj)
        rw [hV0]
        ring
      · have hik : ij.1 = k := by omega
        have hjk : ij.2 = k := by omega
        rw [hik, hjk]
        ring
  rcases eq_or_ne (Wline z U V) 0 with h0 | h0
  · rw [h0]
    simpa using by omega
  · rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      apply h0
      have : (Wline z U V).leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, h, hcoeff]
      exact Polynomial.leadingCoeff_eq_zero.mp this

/-- **One-line strong clause** (paper Appendix A root count):
`2k−1` distinct nonzero real parameters on a non-resonant line force any
degree-`≤ k` complex pair with vanishing secant forms to be dependent. -/
theorem line_strong_of_vanishing {z : ℂ} (hz : z ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hres : ∀ m : ℕ, 0 < m → m ≤ k →
      ((starRingEnd ℂ z) / z) ^ m ≠ 1)
    (S : Finset ℝ) (hS0 : (0 : ℝ) ∉ S) (hcard : 2 * k - 1 ≤ S.card)
    {U V : Polynomial ℂ} (hU : U.natDegree ≤ k) (hV : V.natDegree ≤ k)
    (hvals : ∀ t ∈ S, DeltaC (z * (t : ℂ)) U V = 0) :
    ¬ LinearIndependent ℂ ![U, V] := by
  have hW0 : Wline z U V = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
      (Wline z U V) (insert (0 : ℂ) (S.image (fun t => (t : ℝ) : ℝ → ℂ)))
    · intro x hx
      rcases Finset.mem_insert.mp hx with h0 | hS
      · rw [h0]
        exact Wline_eval_zero z U V
      · obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hS
        rw [Wline_eval_ofReal]
        exact hvals t htS
    · have hnotmem : (0 : ℂ) ∉ S.image (fun t => (t : ℝ) : ℝ → ℂ) := by
        intro hmem
        obtain ⟨t, ht, h0⟩ := Finset.mem_image.mp hmem
        apply hS0
        have : t = (0 : ℝ) := by exact_mod_cast h0
        rwa [this] at ht
      rw [Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective _ Complex.ofReal_injective]
      have := Wline_natDegree_lt (z := z) hk hU hV
      omega
  exact line_bpf hz hres hU hV (sub_eq_zero.mp hW0)

/-! ### The concrete non-resonant witness line -/

/-- The witness line direction: `exp(iπ/(2n))`, whose conjugate-to-self
ratio `exp(−iπ/n)` has multiplicative order `2n > k` for every degree
`k < n` occurring in the strong clause. -/
noncomputable def lineWitnessPoint (n : ℕ) : ℂ :=
  Complex.exp (((Real.pi / (2 * n) : ℝ) : ℂ) * Complex.I)

lemma lineWitnessPoint_ne_zero (n : ℕ) : lineWitnessPoint n ≠ 0 :=
  Complex.exp_ne_zero _

lemma conj_lineWitnessPoint (n : ℕ) :
    starRingEnd ℂ (lineWitnessPoint n)
      = Complex.exp (-(((Real.pi / (2 * n) : ℝ) : ℂ) * Complex.I)) := by
  rw [lineWitnessPoint, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- The conjugate-to-self ratio of the witness direction. -/
lemma ratio_lineWitnessPoint (n : ℕ) :
    (starRingEnd ℂ (lineWitnessPoint n)) / lineWitnessPoint n
      = Complex.exp ((-(2 * (Real.pi / (2 * n)) : ℝ) : ℂ) * Complex.I) := by
  rw [conj_lineWitnessPoint, lineWitnessPoint, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-- Non-resonance of the witness direction: no power up to `n − 1` of the
ratio equals one. -/
theorem lineWitnessPoint_nonresonant (n : ℕ) (hn : 2 ≤ n) :
    ∀ m : ℕ, 0 < m → m ≤ n - 1 →
      ((starRingEnd ℂ (lineWitnessPoint n)) / lineWitnessPoint n) ^ m
        ≠ 1 := by
  intro m hm hmn h1
  rw [ratio_lineWitnessPoint, ← Complex.exp_nat_mul] at h1
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp h1
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : n ≠ 0)
  -- collapse to an equality of real multiples of `I`
  have hj' : (((m : ℝ) * (-(2 * (Real.pi / (2 * n)))) : ℝ) : ℂ) * Complex.I
      = (((j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    push_cast at hj
    linear_combination hj
  have hreal : (m : ℝ) * (-(2 * (Real.pi / (2 * n))))
      = (j : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hj'
    simp only [Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_one, mul_zero,
      zero_mul, add_zero, zero_add] at him
    exact him
  -- cancel `π` and clear denominators: `m = 2n·(−j)`
  have hπcancel : Real.pi * (-(m : ℝ) / n) = Real.pi * ((j : ℝ) * 2) := by
    field_simp at hreal ⊢
    linarith
  have hfrac : -(m : ℝ) / n = (j : ℝ) * 2 :=
    mul_left_cancel₀ (ne_of_gt hπ) hπcancel
  have hint : -(m : ℝ) = 2 * (n : ℝ) * (j : ℝ) := by
    field_simp at hfrac
    linarith
  have hintZ : -(m : ℤ) = 2 * (n : ℤ) * j := by
    exact_mod_cast hint
  have hmZ : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hmnZ : (m : ℤ) ≤ (n : ℤ) - 1 := by
    have h' : m + 1 ≤ n := by omega
    have := (Nat.cast_le (α := ℤ)).mpr h'
    push_cast at this
    omega
  have hnZ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  by_cases hj0 : j < 0
  · have hj1 : (1 : ℤ) ≤ -j := by omega
    have h2 : 2 * (n : ℤ) * 1 ≤ 2 * (n : ℤ) * (-j) :=
      mul_le_mul_of_nonneg_left hj1 (by omega)
    have hneg : 2 * (n : ℤ) * (-j) = -(2 * (n : ℤ) * j) := by ring
    rw [mul_one, hneg] at h2
    omega
  · have hj1 : (0 : ℤ) ≤ j := by omega
    have hle : (0 : ℤ) ≤ 2 * (n : ℤ) * j :=
      mul_nonneg (by omega) hj1
    omega

end

end PhaseRetrieval
