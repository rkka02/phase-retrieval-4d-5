/-
CONDITIONAL INTERFACE (v2.0 whitelist) and the assembled classification.

Exactly two custom assumptions remain, both classical/literature packages —
published theorems stated with their full hypotheses so that the Lean proof
must discharge every application condition:

  `ax_odd_catalan_real_section` — the odd-degree real-section principle for
    split real structures plus the classical Plücker degree
    `deg Gr(2,n+1) = C_{n−1}`;
  `ax_parity_kernel` — the CEHV rank-2 Hermitian kernel criterion with the
    classical determinantal degree formula.

Both former PROJECT-INTERNAL assumptions have been DISCHARGED:

  `ax_escape_extraction` (analytic; v1.1) → theorem `escape_extraction`
    (ExtractionLimit.lean, Campaign A);
  `ax_strong_completion` (geometric; v1.x) → theorem `strong_completion`
    (StrongCompletion.lean, Campaign B).

Consequently the paper's key new theorem `even_escape_separator` and the
whole even-dimensional existence pipeline are machine-checked outright, and
the classification is conditional only on the two published classical
inputs.  Documentation, tier table and certificate backing: formal/AXIOMS.md.
-/
import PhaseRetrieval.Frame
import PhaseRetrieval.Doubling
import PhaseRetrieval.Parity
import PhaseRetrieval.SpinorArithmetic
import PhaseRetrieval.EvenEscape
import PhaseRetrieval.ExtractionLimit
import PhaseRetrieval.StrongCompletion

namespace PhaseRetrieval

/-- **Axiom [classical/literature package + paper specialization].**
If `catalan (n−1)` — the degree of `Gr(2, n+1)` — is odd, then any `2n−2`
non-real points have a real plane killing all secant forms.  Three inputs
are packaged (008/review4 §6.1): the classical Plücker degree
`deg Gr(2,n+1) = C_{n−1}`; the odd-degree real-section principle for split
real structures (paper Lemma 6.3, self-contained proof in the paper); and
the paper-specific specialization that the `Δ_z` are real linear forms on
the Plücker space (paper §2, direct computation).
This statement uses the **split real structure** coming from coefficientwise
standard conjugation.  It must not be generalized to an arbitrary
antiholomorphic involution: the quaternionic involution on `ℂP¹` has no fixed
points (008/review2 counterexample).
The oddness hypothesis is the load-bearing one: our provable
`catalan_odd_iff_pow2` decides exactly when this axiom applies. -/
axiom ax_odd_catalan_real_section (n : ℕ) (hn : 2 ≤ n)
    (hodd : Odd (catalan (n - 1)))
    (Z : Fin (2 * n - 2) → ℂ) (him : ∀ j, (Z j).im ≠ 0) :
    ∃ U V : Polynomial ℝ, U.natDegree ≤ n ∧ V.natDegree ≤ n ∧
      LinearIndependent ℝ ![U, V] ∧ ∀ j, Delta (Z j) U V = 0

/-! ### Paper Theorem 4.3, uniform form: reflection symmetry helpers

The escape pattern at rotation `−c` is the pointwise image of the pattern at
`c` under `z ↦ −z̄` (because `ζ_{−c} = −conj ζ_c`), and the separator
property is invariant under that reflection: a real witness pair transforms
by precomposition with `−X`, which flips the sign of every secant form.
These lemmas convert a failing negative rotation into a failing positive
one, so the positive-sequence extraction theorem applies to the full
two-sided statement of paper Theorem 4.3. -/

private lemma evalC_eq_aeval' (z : ℂ) (P : Polynomial ℝ) :
    evalC z P = Polynomial.aeval z P := by
  rw [evalC, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

private lemma evalC_conj' (z : ℂ) (P : Polynomial ℝ) :
    evalC (starRingEnd ℂ z) P = starRingEnd ℂ (evalC z P) := by
  rw [evalC_eq_aeval', evalC_eq_aeval']
  exact Polynomial.aeval_conj P z

private lemma evalC_comp_negX (z : ℂ) (P : Polynomial ℝ) :
    evalC z (P.comp (-Polynomial.X)) = evalC (-z) P := by
  rw [evalC_eq_aeval', evalC_eq_aeval', Polynomial.aeval_comp]
  simp

private lemma natDegree_comp_negX (P : Polynomial ℝ) :
    (P.comp (-Polynomial.X)).natDegree = P.natDegree := by
  rw [Polynomial.natDegree_comp]
  simp

private lemma comp_negX_involutive (P : Polynomial ℝ) :
    (P.comp (-Polynomial.X)).comp (-Polynomial.X) = P := by
  rw [Polynomial.comp_assoc]
  simp [Polynomial.neg_comp, Polynomial.X_comp, Polynomial.comp_X]

private lemma linearIndependent_comp_negX {U V : Polynomial ℝ}
    (h : LinearIndependent ℝ ![U, V]) :
    LinearIndependent ℝ
      ![U.comp (-Polynomial.X), V.comp (-Polynomial.X)] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  refine h s t ?_
  have h2 := congrArg (fun Q : Polynomial ℝ => Q.comp (-Polynomial.X)) hst
  simpa [Polynomial.add_comp, Polynomial.smul_comp, comp_negX_involutive]
    using h2

private lemma delta_negConj (w : ℂ) (U V : Polynomial ℝ) :
    Delta (-(starRingEnd ℂ w)) U V
      = -Delta w (U.comp (-Polynomial.X)) (V.comp (-Polynomial.X)) := by
  unfold Delta
  have h1 : evalC (-(starRingEnd ℂ w)) U
      = starRingEnd ℂ (evalC w (U.comp (-Polynomial.X))) := by
    rw [← evalC_comp_negX, evalC_conj']
  have h2 : evalC (starRingEnd ℂ (-(starRingEnd ℂ w))) V
      = evalC w (V.comp (-Polynomial.X)) := by
    rw [map_neg, Complex.conj_conj, ← evalC_comp_negX]
  rw [h1, h2, evalC_conj']
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The separator property is invariant under the pointwise reflection
`z ↦ −z̄` (the paper's `c ↦ −c` symmetry of the rotated pattern). -/
private lemma isSeparator_negConj {n : ℕ} {Z : Fin (2 * n - 2) → ℂ}
    (hZ : IsSeparator n Z) :
    IsSeparator n (fun j => -(starRingEnd ℂ (Z j))) := by
  obtain ⟨him, hdist, hsep⟩ := hZ
  refine ⟨fun j => ?_, fun j k hjk => ?_, fun U V hU hV hzero => ?_⟩
  · simpa using him j
  · obtain ⟨h1, h2⟩ := hdist j k hjk
    refine ⟨fun he => h1 ?_, fun he => h2 ?_⟩
    · exact (starRingEnd ℂ).injective (neg_injective he)
    · rw [map_neg, Complex.conj_conj] at he
      have h3 := neg_injective he
      calc Z j = starRingEnd ℂ (starRingEnd ℂ (Z j)) :=
            (Complex.conj_conj _).symm
        _ = starRingEnd ℂ (Z k) := by rw [h3]
  · have hzero' : ∀ j, Delta (Z j)
        (U.comp (-Polynomial.X)) (V.comp (-Polynomial.X)) = 0 := by
      intro j
      have hj : Delta (-(starRingEnd ℂ (Z j))) U V = 0 := hzero j
      rw [delta_negConj] at hj
      exact neg_eq_zero.mp hj
    have hnli := hsep (U.comp (-Polynomial.X)) (V.comp (-Polynomial.X))
      (by rw [natDegree_comp_negX]; exact hU)
      (by rw [natDegree_comp_negX]; exact hV) hzero'
    exact fun hli => hnli (linearIndependent_comp_negX hli)

private lemma zeta_neg (c : ℝ) : zeta (-c) = -(starRingEnd ℂ (zeta c)) := by
  apply Complex.ext
  · simp
  · simp

private lemma pattern_reflect (d : ℕ) (c : ℝ) :
    (fun j : Fin (2 * (d - 1) - 2) => (zeta c) * (escapePattern d j : ℂ))
      = fun j => -(starRingEnd ℂ ((zeta (-c)) * (escapePattern d j : ℂ))) := by
  funext j
  rw [map_mul, Complex.conj_ofReal, zeta_neg, map_neg, Complex.conj_conj,
    neg_mul, neg_neg]

/-- **Paper Theorem 4.3 in its full uniform form — a THEOREM with no custom
axioms.**  There is a threshold `ε > 0` such that *every* rotation `c` with
`0 < |c| < ε` turns the escape pattern into a `(d−1)`-separator.  The
contradiction pipeline: if no such threshold exists, failing rotations
accumulate at `0`; the reflection lemmas above fold negative rotations onto
positive ones; the side conditions (non-reality, distinctness,
non-conjugacy — proved in EvenEscape.lean) locate each failure in the
separation clause, producing failing pairs for every small `c > 0`; the
extraction theorem `escape_extraction` (ExtractionLimit.lean — the former
axiom `ax_escape_extraction`, discharged in Campaign A) converts these into
the jet-relation data package; and the formalized algebraic core
`escape_algebraic` (paper Steps 4–5, the part where external review had
found a prose gap) refutes it. -/
theorem even_escape_eventually (d : ℕ) (hd : 4 ≤ d) (hev : Even d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℝ, 0 < |c| → |c| < ε →
      IsSeparator (d - 1)
        (fun j => (zeta c) * (escapePattern d j : ℂ)) := by
  classical
  by_contra hno
  push_neg at hno
  have hfail : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ c < ε ∧ c < 1 ∧
      ∃ U V : Polynomial ℝ, U.natDegree ≤ d - 1 ∧ V.natDegree ≤ d - 1 ∧
        LinearIndependent ℝ ![U, V] ∧
        ∀ j, Delta ((zeta c) * (escapePattern d j : ℂ)) U V = 0 := by
    intro ε hε
    obtain ⟨c, hc0, hcm, hns⟩ := hno (min ε 1) (lt_min hε one_pos)
    have hcε : |c| < ε := lt_of_lt_of_le hcm (min_le_left _ _)
    have hc1 : |c| < 1 := lt_of_lt_of_le hcm (min_le_right _ _)
    have hns' : ¬ IsSeparator (d - 1)
        (fun j => (zeta |c|) * (escapePattern d j : ℂ)) := by
      rcases abs_cases c with ⟨hac, _⟩ | ⟨hac, _⟩
      · rwa [hac]
      · rw [hac]
        intro hsep
        apply hns
        have h2 : IsSeparator (d - 1)
            (fun j => -(starRingEnd ℂ
              ((zeta (-c)) * (escapePattern d j : ℂ)))) :=
          isSeparator_negConj hsep
        rw [pattern_reflect d c]
        exact h2
    refine ⟨|c|, hc0, hcε, hc1, ?_⟩
    have hA : ∀ j : Fin (2 * (d - 1) - 2),
        ((zeta |c|) * (escapePattern d j : ℂ)).im ≠ 0 :=
      fun j => escapePoint_im_ne_zero hc0 hc1 d j
    have hB : ∀ j k : Fin (2 * (d - 1) - 2), j ≠ k →
        (zeta |c|) * (escapePattern d j : ℂ)
          ≠ (zeta |c|) * (escapePattern d k : ℂ) ∧
        (zeta |c|) * (escapePattern d j : ℂ)
          ≠ starRingEnd ℂ ((zeta |c|) * (escapePattern d k : ℂ)) :=
      fun _ _ hjk => escapePoint_distinct hc0 hc1 d hjk
    have hC : ¬ (∀ U V : Polynomial ℝ,
        U.natDegree ≤ d - 1 → V.natDegree ≤ d - 1 →
        (∀ j, Delta ((zeta |c|) * (escapePattern d j : ℂ)) U V = 0) →
        ¬ LinearIndependent ℝ ![U, V]) := by
      intro hCC
      exact hns' ⟨hA, hB, hCC⟩
    push_neg at hC
    obtain ⟨U, V, hU, hV, hΔ, hL⟩ := hC
    exact ⟨U, V, hU, hV, hL, hΔ⟩
  obtain ⟨b, k, N, E, F, Rt, hbk, hNne, hNdeg, hNnn, hE, hF, hcop, hlin,
    hRt, hjet⟩ := escape_extraction d hd hev hfail
  exact escape_algebraic d hd hev b k N E F Rt hbk hNne hNdeg hNnn
    hE hF hcop hlin hRt hjet

/-- **Paper Theorem 4.3 in separator form** — the existential consequence
of `even_escape_eventually` used by the classification assembly. -/
theorem even_escape_separator (d : ℕ) (hd : 4 ≤ d) (hev : Even d) :
    ∃ Z : Fin (2 * (d - 1) - 2) → ℂ, IsSeparator (d - 1) Z := by
  obtain ⟨ε, hε, hall⟩ := even_escape_eventually d hd hev
  have h0 : (0 : ℝ) < min (ε / 2) (1 / 2) := by positivity
  refine ⟨_, hall (min (ε / 2) (1 / 2)) ?_ ?_⟩
  · rwa [abs_of_pos h0]
  · rw [abs_of_pos h0]
    calc min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
      _ < ε := by linarith

/- The former axiom `ax_strong_completion` (project-internal, geometric;
paper Lemmas 3.2–3.4, registered weaker corollary — DEVIATIONS.md D3) has
been DISCHARGED: it is now the theorem `strong_completion`
(StrongCompletion.lean, Campaign B), proved with no custom axioms via the
non-resonant witness line, the Plücker–Macaulay slice elimination, and the
compactness persistence of the separator property. -/

/-- **Axiom [classical/literature theorem package].**
If `Δ_d` is odd and `m ≤ 4d−5`, every frame admits a nonzero Hermitian
rank-≤2 kernel element; hence phase retrieval fails.  Packaged inputs
(008/review4 §6.4): the rank-2 Hermitian kernel criterion (CEHV Prop. 3.1),
the dyadic lower bound route (CEHV Prop. 5.4 / Lemma 5.5), the classical
determinantal degree formula, and the non-generic-section limiting argument
(paper Lemma 6.3).  Our provable content deciding applicability is
`detDegree_odd_iff`. -/
axiom ax_parity_kernel (d m : ℕ) (hd : 4 ≤ d) (hodd : Odd (detDegree d))
    (hm : m ≤ 4 * d - 5) (A : Fin m → Fin d → ℂ) :
    ¬ IsPhaseRetrievable A

/-! ### Assembly (fully formalized over the interface) -/

/-- Registry T7 in its public frame-level form: at a dyadic exceptional
dimension, every family of at most `4d-5` vectors fails phase retrieval. -/
theorem parityLower (d m : ℕ) (hd : 4 ≤ d)
    (hpow : ∃ k : ℕ, d - 1 = 2 ^ k) (hm : m ≤ 4 * d - 5)
    (A : Fin m → Fin d → ℂ) : ¬ IsPhaseRetrievable A := by
  exact ax_parity_kernel d m hd ((detDegree_odd_iff d hd).2 hpow) hm A

/-- Separator existence, forward half: `n` not a power of two ⟹ an
`n`-separator exists. (Even escape base + doubling tower; the parity lemma
`catalan_odd_iff_pow2` gates the axiom on the other side.) -/
theorem separator_exists_of_not_pow2 (n : ℕ) (hn : 3 ≤ n)
    (h : ¬ ∃ ν : ℕ, n = 2 ^ ν) :
    ∃ Z : Fin (2 * n - 2) → ℂ, IsSeparator n Z := by
  classical
  revert hn h
  refine Nat.strong_induction_on n ?_
  intro n ih hn hnp
  rcases Nat.even_or_odd n with hev | hod
  · let q := n / 2
    have hnq : 2 * q = n := by
      exact Nat.two_mul_div_two_of_even hev
    have hq_lt : q < n := by
      dsimp [q]
      omega
    have hq_not_pow : ¬ ∃ ν : ℕ, q = 2 ^ ν := by
      rintro ⟨ν, hν⟩
      apply hnp
      refine ⟨ν + 1, ?_⟩
      rw [← hnq, hν, pow_succ]
      omega
    have hq_ge : 3 ≤ q := by
      have hq_two : 2 ≤ q := by omega
      have hq_ne_two : q ≠ 2 := by
        intro hq
        apply hq_not_pow
        exact ⟨1, by omega⟩
      omega
    obtain ⟨W, hW⟩ := ih q hq_lt hq_ge hq_not_pow
    obtain ⟨W', hW'⟩ := strong_completion q (by omega) W hW
    let r : Fin (2 * q) → ℝ := fun j => (j.1 : ℝ) + 1
    have hr : Function.Injective r := by
      intro a b hab
      apply Fin.ext
      dsimp [r] at hab
      have hab' : (a.val : ℝ) = b.val := by linarith
      exact_mod_cast hab'
    have hrpos : ∀ j, 0 < r j := by
      intro j
      dsimp [r]
      positivity
    choose z hz using fun l =>
      IsAlgClosed.exists_pow_nat_eq (W' l) (by omega : 0 < 2)
    have hdisj : ∀ l k, l ≠ k →
        z l ≠ z k ∧ z l ≠ starRingEnd ℂ (z k) := by
      intro l k hlk
      constructor
      · intro heq
        apply (hW'.1.2.1 l k hlk).1
        rw [← hz l, ← hz k, heq]
      · intro heq
        apply (hW'.1.2.1 l k hlk).2
        rw [← hz l, ← hz k, heq]
        simp
    have hdoub := doubling (n := q) (by omega) W' hW' r hr hrpos z hz hdisj
    rw [← hnq]
    exact ⟨_, hdoub⟩
  · have heven_succ : Even (n + 1) := hod.add_one
    obtain ⟨Z, hZ⟩ := even_escape_separator (n + 1) (by omega) heven_succ
    exact ⟨Z, hZ⟩

/-- Separator nonexistence at powers of two. -/
theorem no_separator_of_pow2 (n : ℕ) (hn : 2 ≤ n) (h : ∃ ν : ℕ, n = 2 ^ ν)
    (Z : Fin (2 * n - 2) → ℂ) : ¬ IsSeparator n Z := by
  intro hZ
  have hodd : Odd (catalan (n - 1)) :=
    (catalan_odd_iff_pow2 n (by omega)).2 h
  obtain ⟨U, V, hU, hV, hlin, hzero⟩ :=
    ax_odd_catalan_real_section n hn hodd Z hZ.1
  exact (hZ.2.2 U V hU hV hzero) hlin

/-- Registry R3⑤ as one iff theorem.  The two directional lemmas above are
kept public because they are useful independently in the classification. -/
theorem separator_existence (n : ℕ) (hn : 3 ≤ n) :
    (∃ Z : Fin (2 * n - 2) → ℂ, IsSeparator n Z) ↔
      ¬ ∃ ν : ℕ, n = 2 ^ ν := by
  constructor
  · rintro ⟨Z, hZ⟩ hpow
    exact no_separator_of_pow2 n (by omega) hpow Z hZ
  · exact separator_exists_of_not_pow2 n hn

/-- Registry R3④ (tower propagation).  A phase-retrieving moment-curve
family with the prescribed real/non-real split in dimension `d` produces a
`4(2d-1)-5`-vector phase-retrieving family in dimension `2d-1`. -/
theorem propagation {d : ℕ} (hd : 4 ≤ d)
    (R : Fin (2 * d - 1) → ℝ) (hR : Function.Injective R)
    (Z : Fin (2 * (d - 1) - 2) → ℂ)
    (him : ∀ j, (Z j).im ≠ 0)
    (hdist : ∀ j k, j ≠ k →
      Z j ≠ Z k ∧ Z j ≠ starRingEnd ℂ (Z k))
    (hPR : IsPhaseRetrievable (d := d)
      (Fin.append (fun j => momentCurve d (R j))
                  (fun j => momentCurve d (Z j)))) :
    PR (2 * d - 1) := by
  classical
  have hsep := separator_of_pr_frame hd R hR Z him hdist hPR
  obtain ⟨W, hW⟩ := strong_completion (d - 1) (by omega) Z hsep
  let r : Fin (2 * (d - 1)) → ℝ := fun j => (j.val : ℝ) + 1
  have hr : Function.Injective r := by
    intro a b hab
    apply Fin.ext
    dsimp [r] at hab
    have hab' : (a.val : ℝ) = b.val := by linarith
    exact_mod_cast hab'
  have hrpos : ∀ j, 0 < r j := by
    intro j
    dsimp [r]
    positivity
  choose z hz using fun l =>
    IsAlgClosed.exists_pow_nat_eq (W l) (by omega : 0 < 2)
  have hzdisj : ∀ l k, l ≠ k →
      z l ≠ z k ∧ z l ≠ starRingEnd ℂ (z k) := by
    intro l k hlk
    constructor
    · intro heq
      apply (hW.1.2.1 l k hlk).1
      rw [← hz l, ← hz k, heq]
    · intro heq
      apply (hW.1.2.1 l k hlk).2
      rw [← hz l, ← hz k, heq]
      simp
  have hlift := doubling (n := d - 1) (by omega) W hW r hr hrpos z hz hzdisj
  obtain ⟨W₂, hW₂⟩ := strong_completion (2 * (d - 1)) (by omega) _ hlift
  have hW₂' : IsStrongSeparator ((2 * (d - 1) + 1) - 1) W₂ := by
    simpa using hW₂
  have hpr : PR (2 * (d - 1) + 1) :=
    pr_of_strongSeparator (d := 2 * (d - 1) + 1) (by omega) W₂ hW₂'
  simpa only [show 2 * (d - 1) + 1 = 2 * d - 1 by omega] using hpr

/-- **Main theorem (registry T8): complete classification.**
For `d ≥ 4`: `PR d ↔ d − 1` is not a power of two. -/
theorem classification (d : ℕ) (hd : 4 ≤ d) :
    PR d ↔ ¬ ∃ k : ℕ, d - 1 = 2 ^ k := by
  constructor
  · intro hPR hpow
    obtain ⟨A, hA⟩ := hPR
    exact (parityLower d (4 * d - 5) hd hpow (by omega) A) hA
  · intro hnp
    obtain ⟨Z, hZ⟩ := separator_exists_of_not_pow2 (d - 1) (by omega) hnp
    obtain ⟨Z', hZ'⟩ := strong_completion (d - 1) (by omega) Z hZ
    exact pr_of_strongSeparator hd Z' hZ'

end PhaseRetrieval
