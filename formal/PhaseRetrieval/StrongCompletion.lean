/-
Strong completion of separators (Campaign B, SC-4; the former
`ax_strong_completion`, discharged).

Paper source: Lemma `lem:strongcompletion`.  The Lean statement is the
registered weaker corollary (existence only; DEVIATIONS.md D3).  Proof
route (constructive replacement for the paper's incidence-variety
dimension count, certifying the same statement): move the given separator
along the pencil towards the non-resonant witness line; each strong clause
`(k, I)` is a parametric homogeneous Plücker system that has only the
trivial solution at the witness end (`line_strong_of_vanishing` +
`plucker_decompose`), hence — by the Macaulay slice engine
(`ParamSystem.cofinite_sol_trivial`) — at all but finitely many parameters;
the separator property itself persists near the start
(`isSeparator_path_eventually`); a parameter avoiding the finite bad set
inside the persistence window gives the strong separator.

No custom axioms.
-/
import PhaseRetrieval.LineBPF
import PhaseRetrieval.PluckerDecomp
import PhaseRetrieval.SeparatorOpen
import PhaseRetrieval.MvSliceMatrix

set_option maxHeartbeats 1600000

open Polynomial

namespace PhaseRetrieval

noncomputable section

/-! ### Path coefficient polynomials -/

/-- The path point `z_j(u) = (1−u)Z₀ + uZ₁` as a `ℂ[u]`-polynomial. -/
def zPathPoly {N : ℕ} (Z₀ Z₁ : Fin N → ℂ) (j : Fin N) : Polynomial ℂ :=
  Polynomial.C (Z₀ j) + Polynomial.C (Z₁ j - Z₀ j) * Polynomial.X

/-- The conjugate path point as a `ℂ[u]`-polynomial (agreeing with the
honest conjugate for real parameters). -/
def wPathPoly {N : ℕ} (Z₀ Z₁ : Fin N → ℂ) (j : Fin N) : Polynomial ℂ :=
  Polynomial.C (starRingEnd ℂ (Z₀ j))
    + Polynomial.C (starRingEnd ℂ (Z₁ j) - starRingEnd ℂ (Z₀ j))
      * Polynomial.X

lemma zPathPoly_eval_real {N : ℕ} (Z₀ Z₁ : Fin N → ℂ) (j : Fin N)
    (t : ℝ) :
    (zPathPoly Z₀ Z₁ j).eval (t : ℂ) = pathZ Z₀ Z₁ t j := by
  simp only [zPathPoly, pathZ, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Complex.real_smul]
  push_cast
  ring

lemma wPathPoly_eval_real {N : ℕ} (Z₀ Z₁ : Fin N → ℂ) (j : Fin N)
    (t : ℝ) :
    (wPathPoly Z₀ Z₁ j).eval (t : ℂ)
      = starRingEnd ℂ (pathZ Z₀ Z₁ t j) := by
  simp only [wPathPoly, pathZ, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Complex.real_smul, map_add,
    map_mul, Complex.conj_ofReal]
  push_cast
  ring

@[simp] lemma pathZ_one {N : ℕ} (Z₀ Z₁ : Fin N → ℂ) :
    pathZ Z₀ Z₁ 1 = Z₁ := by
  funext j
  simp [pathZ]

/-! ### The parametric strong-clause system for one `(k, I)` -/

variable {N : ℕ}

/-- The `(k, I)` strong-clause system along the path: antisymmetry
generators, the Plücker three-term quadrics, and one secant linear form per
point of `I`, with path-polynomial coefficients. -/
def strongSystem (Z₀ Z₁ : Fin N → ℂ) (k : ℕ) (I : Finset (Fin N)) :
    ParamSystem (Fin (k + 1) × Fin (k + 1)) where
  γ := (Fin (k + 1) × Fin (k + 1))
    ⊕ (({j // j ∈ I}) ⊕ (Fin (k + 1) × Fin (k + 1) × Fin (k + 1)
        × Fin (k + 1)))
  fin := inferInstance
  gen := fun c => match c with
    | Sum.inl (a, b) => MvPolynomial.X (a, b) + MvPolynomial.X (b, a)
    | Sum.inr (Sum.inl j) => ∑ p : Fin (k + 1) × Fin (k + 1),
        MvPolynomial.C (zPathPoly Z₀ Z₁ j.1 ^ (p.1 : ℕ)
            * wPathPoly Z₀ Z₁ j.1 ^ (p.2 : ℕ))
          * MvPolynomial.X p
    | Sum.inr (Sum.inr (a, b, c, e)) =>
        MvPolynomial.X (a, b) * MvPolynomial.X (c, e)
        - MvPolynomial.X (a, c) * MvPolynomial.X (b, e)
        + MvPolynomial.X (a, e) * MvPolynomial.X (b, c)
  deg := fun c => match c with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr _) => 2
  homog := by
    rintro (⟨a, b⟩ | (j | ⟨a, b, c, e⟩))
    · exact (MvPolynomial.isHomogeneous_X _ _).add
        (MvPolynomial.isHomogeneous_X _ _)
    · apply MvPolynomial.IsHomogeneous.sum
      intro p _
      have h1 := MvPolynomial.isHomogeneous_X (R := Polynomial ℂ)
        (σ := Fin (k + 1) × Fin (k + 1)) p
      have h0 := MvPolynomial.isHomogeneous_C
        (σ := Fin (k + 1) × Fin (k + 1))
        (zPathPoly Z₀ Z₁ j.1 ^ (p.1 : ℕ)
          * wPathPoly Z₀ Z₁ j.1 ^ (p.2 : ℕ))
      simpa using h0.mul h1
    · have hX : ∀ p : Fin (k + 1) × Fin (k + 1),
          (MvPolynomial.X p : MvPolynomial _ (Polynomial ℂ)).IsHomogeneous 1 :=
        fun p => MvPolynomial.isHomogeneous_X _ _
      have h2 : ∀ p q : Fin (k + 1) × Fin (k + 1),
          ((MvPolynomial.X p * MvPolynomial.X q :
            MvPolynomial _ (Polynomial ℂ))).IsHomogeneous 2 := by
        intro p q
        simpa using (hX p).mul (hX q)
      exact ((h2 _ _).sub (h2 _ _)).add (h2 _ _)

/-- Solutions of the strong system at a real parameter, unpacked. -/
lemma strongSystem_sol_iff (Z₀ Z₁ : Fin N → ℂ) (k : ℕ)
    (I : Finset (Fin N)) (t : ℝ)
    (P : Fin (k + 1) × Fin (k + 1) → ℂ) :
    (strongSystem Z₀ Z₁ k I).Sol (t : ℂ) P ↔
      (∀ a b, P (a, b) + P (b, a) = 0) ∧
      (∀ a b c e : Fin (k + 1),
        P (a, b) * P (c, e) - P (a, c) * P (b, e)
          + P (a, e) * P (b, c) = 0) ∧
      (∀ j ∈ I, ∑ p : Fin (k + 1) × Fin (k + 1),
        (pathZ Z₀ Z₁ t j) ^ (p.1 : ℕ)
          * (starRingEnd ℂ (pathZ Z₀ Z₁ t j)) ^ (p.2 : ℕ) * P p = 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a b
      have hc := h (Sum.inl (a, b))
      simpa [ParamSystem.at, strongSystem] using hc
    · intro a b c e
      have hc := h (Sum.inr (Sum.inr (a, b, c, e)))
      simpa [ParamSystem.at, strongSystem] using hc
    · intro j hj
      have hc := h (Sum.inr (Sum.inl ⟨j, hj⟩))
      simp only [ParamSystem.at, strongSystem, 
        map_mul, MvPolynomial.map_C, MvPolynomial.map_X, map_sum,
        MvPolynomial.eval_sum, MvPolynomial.eval_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.coe_evalRingHom,
        zPathPoly_eval_real, wPathPoly_eval_real] at hc
      exact hc
  · intro ⟨h1, h2, h3⟩ c
    match c with
    | Sum.inl (a, b) =>
      simpa [ParamSystem.at, strongSystem] using h1 a b
    | Sum.inr (Sum.inr (a, b, c', e)) =>
      simpa [ParamSystem.at, strongSystem] using h2 a b c' e
    | Sum.inr (Sum.inl j) =>
      have := h3 j.1 j.2
      simp only [ParamSystem.at, strongSystem,
        map_mul, MvPolynomial.map_C, MvPolynomial.map_X, map_sum,
        MvPolynomial.eval_sum, MvPolynomial.eval_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.coe_evalRingHom,
        zPathPoly_eval_real, wPathPoly_eval_real]
      exact this

/-! ### Minor arrays and the secant linear form -/

/-- Remaining coefficients of the complex coefficient dictionary vanish. -/
lemma polyVecC_of_natDegree_lt {d : ℕ} (p : Polynomial ℂ)
    (hp : p.natDegree < d) :
    polyVecC (fun i : Fin d => p.coeff i) = p := by
  apply Polynomial.ext
  intro m
  by_cases hm : m < d
  · exact polyVecC_coeff_lt (fun i : Fin d => p.coeff i) ⟨m, hm⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (polyVecC_natDegree_le _) (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- The secant linear form of a minor array is the complex secant form of
the pair. -/
lemma rowSum_eq_deltaC (z : ℂ) {k : ℕ} (x y : Fin (k + 1) → ℂ) :
    ∑ p : Fin (k + 1) × Fin (k + 1),
      z ^ (p.1 : ℕ) * (starRingEnd ℂ z) ^ (p.2 : ℕ)
        * (x p.1 * y p.2 - x p.2 * y p.1)
      = DeltaC z (polyVecC x) (polyVecC y) := by
  rw [DeltaC, polyVecC_aeval, polyVecC_aeval, polyVecC_aeval,
    polyVecC_aeval, Finset.sum_mul_sum, Finset.sum_mul_sum]
  have hsplit : ∑ p : Fin (k + 1) × Fin (k + 1),
      z ^ (p.1 : ℕ) * (starRingEnd ℂ z) ^ (p.2 : ℕ)
        * (x p.1 * y p.2 - x p.2 * y p.1)
      = (∑ p : Fin (k + 1) × Fin (k + 1),
          z ^ (p.1 : ℕ) * (starRingEnd ℂ z) ^ (p.2 : ℕ)
            * (x p.1 * y p.2))
        - ∑ p : Fin (k + 1) × Fin (k + 1),
            z ^ (p.1 : ℕ) * (starRingEnd ℂ z) ^ (p.2 : ℕ)
              * (x p.2 * y p.1) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit]
  congr 1
  · rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  · rw [show (∑ p : Fin (k + 1) × Fin (k + 1),
        z ^ (p.1 : ℕ) * (starRingEnd ℂ z) ^ (p.2 : ℕ)
          * (x p.2 * y p.1))
        = ∑ p : Fin (k + 1) × Fin (k + 1),
            z ^ (p.2 : ℕ) * (starRingEnd ℂ z) ^ (p.1 : ℕ)
              * (x p.1 * y p.2) from
      Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => by
        simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

/-- Independence of the coefficient polynomials yields a nonzero minor. -/
lemma exists_minor_ne_zero {k : ℕ} {x y : Fin (k + 1) → ℂ}
    (hlin : LinearIndependent ℂ ![polyVecC x, polyVecC y]) :
    ∃ a b, x a * y b - x b * y a ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  by_cases hx0 : x = 0
  · apply hlin.ne_zero 0
    have : polyVecC x = 0 := by
      rw [hx0, polyVecC]
      simp
    simpa using this
  · obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hx0
    simp only [Pi.zero_apply] at ha₀
    have hy : ∀ b, y b = (y a₀ / x a₀) * x b := by
      intro b
      rw [div_mul_eq_mul_div, eq_div_iff ha₀]
      linear_combination hcon a₀ b
    have hyx : polyVecC y = Polynomial.C (y a₀ / x a₀) * polyVecC x := by
      rw [polyVecC, polyVecC, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hy i, ← mul_assoc, ← Polynomial.C_mul]
    have hrel : (y a₀ / x a₀) • polyVecC x + (-1 : ℂ) • polyVecC y = 0 := by
      rw [neg_one_smul, Polynomial.smul_eq_C_mul, hyx]
      ring
    have hz := hlin.eq_zero_of_pair hrel
    exact one_ne_zero (neg_eq_zero.mp hz.2)

/-! ### Pairs and solutions translate into each other -/

/-- An independent pair with vanishing secant forms on `I` gives a nonzero
solution of the strong system. -/
lemma sol_of_pair {Z₀ Z₁ : Fin N → ℂ} {k : ℕ} {I : Finset (Fin N)}
    {t : ℝ} {U V : Polynomial ℂ}
    (hU : U.natDegree ≤ k) (hV : V.natDegree ≤ k)
    (hlin : LinearIndependent ℂ ![U, V])
    (hvals : ∀ j ∈ I, DeltaC (pathZ Z₀ Z₁ t j) U V = 0) :
    ∃ P : Fin (k + 1) × Fin (k + 1) → ℂ, P ≠ 0 ∧
      (strongSystem Z₀ Z₁ k I).Sol (t : ℂ) P := by
  set x : Fin (k + 1) → ℂ := fun i => U.coeff i with hx
  set y : Fin (k + 1) → ℂ := fun i => V.coeff i with hyd
  have hUeq : polyVecC x = U := polyVecC_of_natDegree_lt U (by omega)
  have hVeq : polyVecC y = V := polyVecC_of_natDegree_lt V (by omega)
  have hlin' : LinearIndependent ℂ ![polyVecC x, polyVecC y] := by
    rw [hUeq, hVeq]
    exact hlin
  refine ⟨fun p => x p.1 * y p.2 - x p.2 * y p.1, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_minor_ne_zero hlin'
    intro h0
    exact hab (by simpa using congrFun h0 (a, b))
  · rw [strongSystem_sol_iff]
    refine ⟨fun a b => by ring, fun a b c e => by ring, ?_⟩
    intro j hj
    rw [rowSum_eq_deltaC, hUeq, hVeq]
    exact hvals j hj

/-- A nonzero solution of the strong system at a real parameter gives an
independent pair with vanishing secant forms on `I`. -/
lemma pair_of_sol {Z₀ Z₁ : Fin N → ℂ} {k : ℕ} {I : Finset (Fin N)}
    {t : ℝ} {P : Fin (k + 1) × Fin (k + 1) → ℂ}
    (hsol : (strongSystem Z₀ Z₁ k I).Sol (t : ℂ) P) (hP0 : P ≠ 0) :
    ∃ U V : Polynomial ℂ, U.natDegree ≤ k ∧ V.natDegree ≤ k ∧
      LinearIndependent ℂ ![U, V] ∧
      ∀ j ∈ I, DeltaC (pathZ Z₀ Z₁ t j) U V = 0 := by
  rw [strongSystem_sol_iff] at hsol
  obtain ⟨hanti', hpl', hrow⟩ := hsol
  set P' : Fin (k + 1) → Fin (k + 1) → ℂ := fun a b => P (a, b) with hP'
  have hanti : ∀ a b, P' a b = -P' b a := by
    intro a b
    have := hanti' a b
    linear_combination this
  have hpl : PluckerRel P' := fun a b c e => hpl' a b c e
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hP0
  simp only [Pi.zero_apply] at hp₀
  obtain ⟨U', V', hminor, -, -, -, -⟩ :=
    plucker_decompose (P := P') hanti hpl (a₀ := p₀.1) (b₀ := p₀.2)
      (by simpa [hP'] using hp₀)
  have hPm : ∀ p : Fin (k + 1) × Fin (k + 1),
      P p = U' p.1 * V' p.2 - U' p.2 * V' p.1 := by
    intro p
    have := hminor p.1 p.2
    simpa [hP'] using this
  refine ⟨polyVecC U', polyVecC V',
    (polyVecC_natDegree_le U').trans (by omega),
    (polyVecC_natDegree_le V').trans (by omega), ?_, ?_⟩
  · apply polyVecC_pair_independent (a := p₀.1) (b := p₀.2)
    rw [← hminor p₀.1 p₀.2]
    simpa [hP'] using hp₀
  · intro j hj
    rw [← rowSum_eq_deltaC]
    rw [show (∑ p : Fin (k + 1) × Fin (k + 1),
        (pathZ Z₀ Z₁ t j) ^ (p.1 : ℕ)
          * (starRingEnd ℂ (pathZ Z₀ Z₁ t j)) ^ (p.2 : ℕ)
          * (U' p.1 * V' p.2 - U' p.2 * V' p.1))
        = ∑ p : Fin (k + 1) × Fin (k + 1),
            (pathZ Z₀ Z₁ t j) ^ (p.1 : ℕ)
              * (starRingEnd ℂ (pathZ Z₀ Z₁ t j)) ^ (p.2 : ℕ) * P p from
      Finset.sum_congr rfl fun p _ => by rw [hPm p]]
    exact hrow j hj

/-! ### Triviality at the witness end and cofinite triviality -/

/-- The concrete witness line for `n`-separator completion. -/
def lineWitness (n : ℕ) : Fin (2 * n - 2) → ℂ :=
  fun j => lineWitnessPoint n * ((((j : ℕ) + 1 : ℕ) : ℝ) : ℂ)

/-- At the witness end of the path, the strong system has only the trivial
solution. -/
lemma strongSystem_sol_trivial_at_one {n : ℕ} (hn : 2 ≤ n)
    (Z₀ : Fin (2 * n - 2) → ℂ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (I : Finset (Fin (2 * n - 2))) (hI : I.card = 2 * k - 1) :
    ∀ P, (strongSystem Z₀ (lineWitness n) k I).Sol (1 : ℂ) P → P = 0 := by
  intro P hsol
  by_contra hP0
  have hsol' : (strongSystem Z₀ (lineWitness n) k I).Sol
      (((1 : ℝ) : ℂ)) P := by
    rwa [Complex.ofReal_one]
  obtain ⟨U, V, hU, hV, hlin, hvals⟩ := pair_of_sol hsol' hP0
  have hvals1 : ∀ j ∈ I, DeltaC (lineWitness n j) U V = 0 := by
    intro j hj
    have := hvals j hj
    rwa [pathZ_one] at this
  set S : Finset ℝ := I.image
    (fun j : Fin (2 * n - 2) => (((j : ℕ) + 1 : ℕ) : ℝ)) with hS
  have hinj : Function.Injective
      (fun j : Fin (2 * n - 2) => (((j : ℕ) + 1 : ℕ) : ℝ)) := by
    intro a b hab
    apply Fin.ext
    have h1 : (((a : ℕ) + 1 : ℕ) : ℝ) = (((b : ℕ) + 1 : ℕ) : ℝ) := hab
    have h2 : ((a : ℕ) + 1 : ℕ) = ((b : ℕ) + 1 : ℕ) := by exact_mod_cast h1
    omega
  refine line_strong_of_vanishing (lineWitnessPoint_ne_zero n) hk1
    (fun m hm hmk => lineWitnessPoint_nonresonant n hn m hm (by omega))
    S ?_ ?_ hU hV ?_ hlin
  · intro hmem
    obtain ⟨j, _, hj0⟩ := Finset.mem_image.mp hmem
    have : ((j : ℕ) + 1 : ℕ) = 0 := by exact_mod_cast hj0.symm
    omega
  · rw [hS, Finset.card_image_of_injective _ hinj, hI]
  · intro t ht
    obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp ht
    exact hvals1 j hjI

/-- The set of real parameters where some `(k, I)` strong clause admits a
nontrivial solution is finite. -/
lemma badSet_finite {n : ℕ} (hn : 2 ≤ n) (Z₀ : Fin (2 * n - 2) → ℂ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (I : Finset (Fin (2 * n - 2))) (hI : I.card = 2 * k - 1) :
    {t : ℝ | ¬ ∀ P, (strongSystem Z₀ (lineWitness n) k I).Sol (t : ℂ) P
      → P = 0}.Finite := by
  have hfin := ParamSystem.cofinite_sol_trivial
    (strongSystem Z₀ (lineWitness n) k I) 1
    (strongSystem_sol_trivial_at_one hn Z₀ hk1 hkn I hI)
  have hsub : {t : ℝ | ¬ ∀ P,
      (strongSystem Z₀ (lineWitness n) k I).Sol (t : ℂ) P → P = 0}
      ⊆ (fun t : ℝ => (t : ℂ)) ⁻¹'
        {u : ℂ | ¬ ∀ P,
          (strongSystem Z₀ (lineWitness n) k I).Sol u P → P = 0} :=
    fun t ht => ht
  exact Set.Finite.subset
    (Set.Finite.preimage Complex.ofReal_injective.injOn hfin) hsub

/-! ### The strong completion -/

/-- **Strong completion** (paper Lemma `lem:strongcompletion`, registered
form; the former `ax_strong_completion`, statement verbatim).  Every
separator admits a strong completion. -/
theorem strong_completion (n : ℕ) (hn : 2 ≤ n)
    (Z : Fin (2 * n - 2) → ℂ) (hZ : IsSeparator n Z) :
    ∃ Z' : Fin (2 * n - 2) → ℂ, IsStrongSeparator n Z' := by
  classical
  obtain ⟨ε, hε, hsep⟩ :=
    isSeparator_path_eventually (Z₁ := lineWitness n) hZ
  -- the union of all bad parameter sets is finite
  have hBad : (⋃ k ∈ Finset.Ioo 0 n, ⋃ I ∈ Finset.powersetCard (2 * k - 1)
      (Finset.univ : Finset (Fin (2 * n - 2))),
      {t : ℝ | ¬ ∀ P, (strongSystem Z (lineWitness n) k I).Sol (t : ℂ) P
        → P = 0}).Finite := by
    apply Set.Finite.biUnion (Finset.Ioo 0 n).finite_toSet
    intro k hk
    apply Set.Finite.biUnion
      (Finset.powersetCard (2 * k - 1) Finset.univ).finite_toSet
    intro I hI
    rw [Finset.mem_coe, Finset.mem_Ioo] at hk
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hI
    exact badSet_finite hn Z hk.1 hk.2 I hI.2
  -- a good parameter inside the persistence window
  have hIoo : (Set.Ioo (0 : ℝ) ε).Infinite := Set.Ioo_infinite hε
  obtain ⟨u, hu⟩ := (hIoo.sdiff hBad).nonempty
  obtain ⟨huIoo, huBad⟩ := hu
  refine ⟨pathZ Z (lineWitness n) u, ?_, ?_⟩
  · exact hsep u (le_of_lt huIoo.1) huIoo.2
  · intro k hk1 hkn I hIcard U V hU hV hvals
    intro hlin
    have hnotbad : ∀ P,
        (strongSystem Z (lineWitness n) k I).Sol (u : ℂ) P → P = 0 := by
      by_contra hbad
      apply huBad
      refine Set.mem_biUnion ?_ (Set.mem_biUnion ?_ hbad)
      · rw [Finset.mem_coe, Finset.mem_Ioo]
        omega
      · rw [Finset.mem_coe, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ I, hIcard⟩
    obtain ⟨P, hP0, hPsol⟩ := sol_of_pair hU hV hlin hvals
    exact hP0 (hnotbad P hPsol)

end

end PhaseRetrieval
