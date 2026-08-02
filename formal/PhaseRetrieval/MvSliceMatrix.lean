/-
The Macaulay slice map for a parametric homogeneous system
(Campaign B, SC-3, steps ③–⑥).

Data: a finite family of generators of `MvPolynomial σ (ℂ[u])`, each
homogeneous (in the `σ`-variables) of degree 1 or 2, with coefficients
polynomial in the parameter `u`.  If the system's affine zero locus at one
parameter `u₀` is `{0}`, then it is `{0}` for all but finitely many `u`:

* Nullstellensatz at `u₀` gives powers `X_s^{D_s}` in the ideal;
* a pigeonhole bound `Dtot` makes every degree-`Dtot` monomial divisible by
  some `X_s^{D_s}`, so the degree-`Dtot` slice of the ideal is everything;
* the slice map is a matrix over `ℂ[u]`; surjectivity at `u₀` propagates
  to cofinitely many `u` (`finite_not_surjective_eval`);
* at a good `u`, scaling invariance of the homogeneous system and the
  slice certificate `X_s^{Dtot} ∈ I(u)` force every solution to vanish.

No custom axioms.
-/
import PhaseRetrieval.PolyMatrixSurj
import Mathlib.RingTheory.Nullstellensatz

set_option maxHeartbeats 1600000

open Polynomial

namespace PhaseRetrieval

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-! ### Homogeneous evaluation scaling -/

/-- Evaluating a homogeneous polynomial at a scaled point multiplies the
value by the scale to the degree. -/
lemma eval_smul_of_isHomogeneous (φ : MvPolynomial σ ℂ) {e : ℕ}
    (hφ : φ.IsHomogeneous e) (lam : ℂ) (P : σ → ℂ) :
    MvPolynomial.eval (fun s => lam * P s) φ
      = lam ^ e * MvPolynomial.eval P φ := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hw := hφ (MvPolynomial.mem_support_iff.mp hd)
  have hdeg : ∑ s ∈ d.support, d s = e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    apply Finset.sum_congr rfl
    intro i _
    simp
  calc MvPolynomial.coeff d φ * ∏ i ∈ d.support, (lam * P i) ^ d i
      = MvPolynomial.coeff d φ
          * ((∏ i ∈ d.support, lam ^ d i)
            * ∏ i ∈ d.support, P i ^ d i) := by
        rw [← Finset.prod_mul_distrib]
        congr 1
        exact Finset.prod_congr rfl fun i _ => mul_pow lam (P i) (d i)
    _ = lam ^ e * (MvPolynomial.coeff d φ
          * ∏ i ∈ d.support, P i ^ d i) := by
        rw [Finset.prod_pow_eq_pow_sum, hdeg]
        ring

/-! ### The parametric generator package -/

/-- A parametric homogeneous system: finitely many generators over
`MvPolynomial σ ℂ[u]`, each homogeneous of known degree. -/
structure ParamSystem (σ : Type*) where
  /-- generator index -/
  γ : Type
  /-- finitely many generators -/
  fin : Fintype γ
  /-- the generators, coefficients polynomial in the parameter -/
  gen : γ → MvPolynomial σ (Polynomial ℂ)
  /-- homogeneity degree of each generator -/
  deg : γ → ℕ
  /-- each generator is homogeneous in the `σ`-variables -/
  homog : ∀ c, (gen c).IsHomogeneous (deg c)

attribute [instance] ParamSystem.fin

/-- The generators at a fixed parameter value. -/
def ParamSystem.at (S : ParamSystem σ) (u : ℂ) (c : S.γ) :
    MvPolynomial σ ℂ :=
  MvPolynomial.map (Polynomial.evalRingHom u) (S.gen c)

lemma ParamSystem.at_isHomogeneous (S : ParamSystem σ) (u : ℂ) (c : S.γ) :
    (S.at u c).IsHomogeneous (S.deg c) :=
  (S.homog c).map _

/-- The solution set of the system at a parameter. -/
def ParamSystem.Sol (S : ParamSystem σ) (u : ℂ) (P : σ → ℂ) : Prop :=
  ∀ c, MvPolynomial.eval P (S.at u c) = 0

/-- Solutions scale (the system is homogeneous). -/
lemma ParamSystem.sol_smul (S : ParamSystem σ) (u : ℂ) {P : σ → ℂ}
    (hP : S.Sol u P) (lam : ℂ) : S.Sol u (fun s => lam * P s) := by
  intro c
  rw [eval_smul_of_isHomogeneous (S.at u c) (S.at_isHomogeneous u c) lam P,
    hP c, mul_zero]

/-- Everything in the ideal vanishes on solutions. -/
lemma ParamSystem.eval_eq_zero_of_mem_span (S : ParamSystem σ) (u : ℂ)
    {P : σ → ℂ} (hP : S.Sol u P) {F : MvPolynomial σ ℂ}
    (hF : F ∈ Ideal.span (Set.range (S.at u))) :
    MvPolynomial.eval P F = 0 := by
  have hle : Ideal.span (Set.range (S.at u))
      ≤ RingHom.ker (MvPolynomial.eval P) := by
    rw [Ideal.span_le]
    rintro g ⟨c, rfl⟩
    exact hP c
  exact hle hF

/-! ### Nullstellensatz certificates at the good parameter -/

/-- If the solution set at `u₀` is trivial, every variable has a power in
the ideal at `u₀`. -/
lemma ParamSystem.exists_pow_mem (S : ParamSystem σ) (u₀ : ℂ)
    (h0 : ∀ P : σ → ℂ, S.Sol u₀ P → P = 0) (s : σ) :
    ∃ D : ℕ, 0 < D ∧
      (MvPolynomial.X s : MvPolynomial σ ℂ) ^ D
        ∈ Ideal.span (Set.range (S.at u₀)) := by
  have hX : (MvPolynomial.X s : MvPolynomial σ ℂ)
      ∈ (Ideal.span (Set.range (S.at u₀))).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical
      (k := ℂ) (K := ℂ), MvPolynomial.mem_vanishingIdeal_iff]
    intro P hPz
    have hsol : S.Sol u₀ P := by
      intro c
      exact MvPolynomial.mem_zeroLocus_iff.mp hPz _
        (Ideal.subset_span ⟨c, rfl⟩)
    rw [h0 P hsol]
    simp
  obtain ⟨D, hD⟩ := hX
  refine ⟨D + 1, Nat.succ_pos D, ?_⟩
  rw [pow_succ]
  exact Ideal.mul_mem_right _ _ hD

/-! ### Box and slice exponent bookkeeping -/

/-- Exponent vectors bounded by `B` in each coordinate. -/
def BoxIdx (σ : Type*) (B : ℕ) := σ → Fin (B + 1)

instance (B : ℕ) : Fintype (BoxIdx σ B) :=
  inferInstanceAs (Fintype (σ → Fin (B + 1)))

instance (B : ℕ) : DecidableEq (BoxIdx σ B) :=
  inferInstanceAs (DecidableEq (σ → Fin (B + 1)))

/-- The exponent finsupp of a box index. -/
def BoxIdx.exp {B : ℕ} (μ : BoxIdx σ B) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun s => (μ s : ℕ))

lemma BoxIdx.exp_apply {B : ℕ} (μ : BoxIdx σ B) (s : σ) :
    μ.exp s = (μ s : ℕ) := rfl

lemma BoxIdx.exp_injective {B : ℕ} :
    Function.Injective (BoxIdx.exp (σ := σ) (B := B)) := by
  intro μ ν h
  funext s
  have hs := congrArg (fun d => d s) h
  exact Fin.ext (by simpa [BoxIdx.exp_apply] using hs)

/-- Total degree of a box index. -/
def BoxIdx.degSum {B : ℕ} (μ : BoxIdx σ B) : ℕ := ∑ s, (μ s : ℕ)

lemma degree_eq_univ_sum (d : σ →₀ ℕ) :
    d.degree = ∑ s, d s := by
  rw [show d.degree = ∑ s ∈ d.support, d s from rfl]
  exact Finset.sum_subset (Finset.subset_univ _)
    (fun s _ hs => Finsupp.notMem_support_iff.mp hs)

lemma BoxIdx.degree_exp {B : ℕ} (μ : BoxIdx σ B) :
    μ.exp.degree = μ.degSum := by
  rw [degree_eq_univ_sum]
  rfl

/-- Encode a coordinatewise-bounded exponent as a box index. -/
def fromExp {B : ℕ} (d : σ →₀ ℕ) (hd : ∀ s, d s ≤ B) : BoxIdx σ B :=
  fun s => ⟨d s, Nat.lt_succ_of_le (hd s)⟩

lemma fromExp_exp {B : ℕ} (d : σ →₀ ℕ) (hd : ∀ s, d s ≤ B) :
    (fromExp d hd).exp = d := by
  ext s
  rfl

/-- The degree-`D` slice: box indices of total degree exactly `D`. -/
def SliceIdx (σ : Type*) [Fintype σ] (D : ℕ) :=
  {μ : BoxIdx σ D // μ.degSum = D}

instance (D : ℕ) : Fintype (SliceIdx σ D) :=
  inferInstanceAs (Fintype {μ : BoxIdx σ D // μ.degSum = D})

instance (D : ℕ) : DecidableEq (SliceIdx σ D) :=
  inferInstanceAs (DecidableEq {μ : BoxIdx σ D // μ.degSum = D})

/-- The pure-power slice point `X_s^D`. -/
def powSlice (s : σ) (D : ℕ) (hD : 0 < D) : SliceIdx σ D := by
  refine ⟨fun t => if t = s then ⟨D, Nat.lt_succ_self D⟩ else 0, ?_⟩
  rw [BoxIdx.degSum, Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    simp [hts]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

lemma powSlice_exp (s : σ) (D : ℕ) (hD : 0 < D) :
    (powSlice s D hD).1.exp = Finsupp.single s D := by
  ext t
  rw [BoxIdx.exp_apply, Finsupp.single_apply]
  by_cases hts : t = s
  · simp [powSlice, hts]
  · simp [powSlice, hts, Ne.symm hts]

/-! ### Decoding box vectors into polynomials -/

/-- The polynomial with the given box coefficients. -/
def decodeBox {B : ℕ} (f : BoxIdx σ B → ℂ) : MvPolynomial σ ℂ :=
  ∑ ν : BoxIdx σ B, MvPolynomial.monomial ν.exp (f ν)

lemma coeff_decodeBox {B : ℕ} (f : BoxIdx σ B → ℂ) (d : σ →₀ ℕ) :
    MvPolynomial.coeff d (decodeBox f)
      = if hd : ∀ s, d s ≤ B then f (fromExp d hd) else 0 := by
  classical
  rw [decodeBox, MvPolynomial.coeff_sum]
  split_ifs with hd
  · rw [Finset.sum_eq_single (fromExp d hd)]
    · rw [MvPolynomial.coeff_monomial, if_pos (fromExp_exp d hd)]
    · intro ν _ hν
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro hexp
      exact hν (BoxIdx.exp_injective (by rw [hexp, fromExp_exp]))
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · apply Finset.sum_eq_zero
    intro ν _
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro hexp
    apply hd
    intro s
    rw [← hexp, BoxIdx.exp_apply]
    exact Nat.lt_succ_iff.mp (ν s).isLt

/-- Decoding the encoded coefficients of a coordinatewise-bounded
polynomial recovers it. -/
lemma decodeBox_encode {B : ℕ} (q : MvPolynomial σ ℂ)
    (hq : ∀ d ∈ q.support, ∀ s, d s ≤ B) :
    decodeBox (fun ν : BoxIdx σ B => MvPolynomial.coeff ν.exp q) = q := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_decodeBox]
  split_ifs with hd
  · rw [fromExp_exp]
  · symm
    by_contra hne
    exact hd (hq d (MvPolynomial.mem_support_iff.mpr hne))

/-- Coordinatewise bound from a total-degree bound. -/
lemma support_bound_of_totalDegree_le {q : MvPolynomial σ ℂ} {B : ℕ}
    (hq : q.totalDegree ≤ B) :
    ∀ d ∈ q.support, ∀ s, d s ≤ B := by
  intro d hd s
  calc d s ≤ ∑ t, d t := Finset.single_le_sum
        (f := fun t => d t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    _ = ∑ t ∈ d.support, d t := ((degree_eq_univ_sum d).symm.trans rfl)
    _ ≤ q.totalDegree := MvPolynomial.le_totalDegree hd
    _ ≤ B := hq

/-! ### The slice matrix -/

/-- The Macaulay slice matrix of a parametric system: rows are degree-`D`
monomials, columns are pairs (generator, box cofactor monomial), entries
are the `ℂ[u]`-coefficients of the shifted generators. -/
def sliceMatrix (S : ParamSystem σ) (B D : ℕ) :
    Matrix (SliceIdx σ D) ((_ : S.γ) × BoxIdx σ B) (Polynomial ℂ) :=
  fun μ p => if p.2.exp ≤ μ.1.exp
    then MvPolynomial.coeff (μ.1.exp - p.2.exp) (S.gen p.1) else 0

/-- The fundamental bridge: matrix–vector products compute slice
coefficients of ideal combinations. -/
lemma sliceMatrix_mulVec (S : ParamSystem σ) (u : ℂ) (B D : ℕ)
    (ξ : ((_ : S.γ) × BoxIdx σ B) → ℂ) (μ : SliceIdx σ D) :
    ((sliceMatrix S B D).map (Polynomial.eval u)).mulVec ξ μ
      = MvPolynomial.coeff μ.1.exp
          (∑ c : S.γ, decodeBox (fun ν => ξ ⟨c, ν⟩) * S.at u c) := by
  classical
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ c : S.γ,
      MvPolynomial.coeff μ.1.exp (decodeBox (fun ν => ξ ⟨c, ν⟩) * S.at u c)
        = ∑ ν : BoxIdx σ B,
            (if ν.exp ≤ μ.1.exp
              then Polynomial.eval u
                (MvPolynomial.coeff (μ.1.exp - ν.exp) (S.gen c))
              else 0) * ξ ⟨c, ν⟩ := by
    intro c
    rw [decodeBox, Finset.sum_mul, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro ν _
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with h
    · rw [ParamSystem.at, MvPolynomial.coeff_map]
      simp [mul_comm]
    · rw [zero_mul]
  rw [show (∑ c : S.γ, MvPolynomial.coeff μ.1.exp
      (decodeBox (fun ν => ξ ⟨c, ν⟩) * S.at u c))
      = ∑ c : S.γ, ∑ ν : BoxIdx σ B,
          (if ν.exp ≤ μ.1.exp
            then Polynomial.eval u
              (MvPolynomial.coeff (μ.1.exp - ν.exp) (S.gen c))
            else 0) * ξ ⟨c, ν⟩ from Finset.sum_congr rfl fun c _ => hterm c]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro ν _
  rw [Matrix.map_apply, sliceMatrix]
  split_ifs with h
  · rfl
  · simp

/-! ### Surjectivity of the slice map at the good parameter -/

/-- If the system has only the trivial solution at `u₀`, some Macaulay
slice map is surjective at `u₀` (with an explicit positive slice degree). -/
theorem exists_sliceMatrix_surjective (S : ParamSystem σ) (u₀ : ℂ)
    (h0 : ∀ P : σ → ℂ, S.Sol u₀ P → P = 0) :
    ∃ B D : ℕ, 0 < D ∧ Function.Surjective
      (((sliceMatrix S B D).map (Polynomial.eval u₀)).mulVecLin) := by
  classical
  choose Dfun hDpos hDmem using S.exists_pow_mem u₀ h0
  set Dmax : ℕ := Finset.univ.sup Dfun with hDmax
  have hpow : ∀ s : σ, (MvPolynomial.X s : MvPolynomial σ ℂ) ^ Dmax
      ∈ Ideal.span (Set.range (S.at u₀)) := by
    intro s
    have hle : Dfun s ≤ Dmax := Finset.le_sup (Finset.mem_univ s)
    have hsplit : (MvPolynomial.X s : MvPolynomial σ ℂ) ^ Dmax
        = MvPolynomial.X s ^ (Dmax - Dfun s) * MvPolynomial.X s ^ Dfun s := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit]
    exact Ideal.mul_mem_left _ _ (hDmem s)
  have hcert : ∀ s : σ, ∃ r : S.γ → MvPolynomial σ ℂ,
      ∑ c, r c * S.at u₀ c = MvPolynomial.X s ^ Dmax := by
    intro s
    exact Ideal.mem_span_range_iff_exists_fun.mp (hpow s)
  choose rfun hrfun using hcert
  set Dtot : ℕ := Fintype.card σ * (Dmax - 1) + 1 with hDtot
  have hDtot0 : 0 < Dtot := Nat.succ_pos _
  set certB : ℕ := Finset.univ.sup
    (fun s : σ => Finset.univ.sup fun c => (rfun s c).totalDegree)
    with hcertB
  set B : ℕ := Dtot + certB with hB
  refine ⟨B, Dtot, hDtot0, ?_⟩
  -- the range of the slice map contains every coordinate vector
  have hrange : ∀ μ : SliceIdx σ Dtot,
      (fun μ' => if μ = μ' then (1 : ℂ) else 0)
        ∈ LinearMap.range
          (((sliceMatrix S B Dtot).map (Polynomial.eval u₀)).mulVecLin) := by
    intro μ
    -- pigeonhole: some variable has exponent at least `Dmax`
    have hnonempty : Nonempty σ := by
      by_contra hempty
      haveI : IsEmpty σ := not_nonempty_iff.mp hempty
      have h0' : μ.1.degSum = 0 := by
        rw [BoxIdx.degSum, Finset.univ_eq_empty]
        simp
      have := μ.2
      omega
    have hDmax1 : 1 ≤ Dmax := by
      obtain ⟨s₁⟩ := hnonempty
      exact le_trans (hDpos s₁) (Finset.le_sup (Finset.mem_univ s₁))
    obtain ⟨s₀, hs₀⟩ : ∃ s : σ, Dmax ≤ μ.1.exp s := by
      by_contra hcon
      push_neg at hcon
      have hbound : μ.1.degSum ≤ Fintype.card σ * (Dmax - 1) := by
        rw [BoxIdx.degSum]
        calc ∑ s, ((μ.1 s : ℕ))
            ≤ ∑ _s : σ, (Dmax - 1) := by
              apply Finset.sum_le_sum
              intro s _
              have := hcon s
              rw [BoxIdx.exp_apply] at this
              omega
          _ = Fintype.card σ * (Dmax - 1) := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
      have := μ.2
      omega
    -- the divided certificate for this monomial
    set ν₀ : σ →₀ ℕ := μ.1.exp - Finsupp.single s₀ Dmax with hν₀
    have hsingle_le : Finsupp.single s₀ Dmax ≤ μ.1.exp := by
      rw [Finsupp.single_le_iff]
      exact hs₀
    have hsum : ν₀ + Finsupp.single s₀ Dmax = μ.1.exp :=
      tsub_add_cancel_of_le hsingle_le
    have hcomb : (MvPolynomial.monomial μ.1.exp (1 : ℂ))
        = ∑ c, (MvPolynomial.monomial ν₀ 1 * rfun s₀ c) * S.at u₀ c := by
      have h1 := hrfun s₀
      calc MvPolynomial.monomial μ.1.exp (1 : ℂ)
          = MvPolynomial.monomial ν₀ 1
            * MvPolynomial.monomial (Finsupp.single s₀ Dmax) 1 := by
            rw [MvPolynomial.monomial_mul, hsum, mul_one]
        _ = MvPolynomial.monomial ν₀ 1 * MvPolynomial.X s₀ ^ Dmax := by
            rw [MvPolynomial.X_pow_eq_monomial]
        _ = MvPolynomial.monomial ν₀ 1 * ∑ c, rfun s₀ c * S.at u₀ c := by
            rw [h1]
        _ = ∑ c, (MvPolynomial.monomial ν₀ 1 * rfun s₀ c) * S.at u₀ c := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro c _
            ring
    -- encode the cofactors in the box
    have hcofbound : ∀ c : S.γ,
        (MvPolynomial.monomial ν₀ 1 * rfun s₀ c).totalDegree ≤ B := by
      intro c
      calc (MvPolynomial.monomial ν₀ 1 * rfun s₀ c).totalDegree
          ≤ (MvPolynomial.monomial ν₀ (1 : ℂ)).totalDegree
            + (rfun s₀ c).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ Dtot + certB := by
            apply Nat.add_le_add
            · calc (MvPolynomial.monomial ν₀ (1 : ℂ)).totalDegree
                  ≤ ν₀.sum fun _ e => e :=
                    MvPolynomial.totalDegree_monomial_le _ _
                _ = ν₀.degree := rfl
                _ ≤ μ.1.exp.degree := by
                    rw [degree_eq_univ_sum, degree_eq_univ_sum]
                    apply Finset.sum_le_sum
                    intro s _
                    rw [hν₀]
                    exact tsub_le_self.trans (le_refl _)
                _ = Dtot := by rw [BoxIdx.degree_exp]; exact μ.2
            · exact le_trans
                (Finset.le_sup (f := fun c' => (rfun s₀ c').totalDegree)
                  (Finset.mem_univ c))
                (Finset.le_sup
                  (f := fun s => Finset.univ.sup
                    fun c' => (rfun s c').totalDegree)
                  (Finset.mem_univ s₀))
        _ = B := hB.symm
    set ξ : ((_ : S.γ) × BoxIdx σ B) → ℂ := fun p =>
      MvPolynomial.coeff p.2.exp (MvPolynomial.monomial ν₀ 1 * rfun s₀ p.1)
      with hξ
    refine ⟨ξ, ?_⟩
    rw [Matrix.mulVecLin_apply]
    funext μ'
    rw [sliceMatrix_mulVec]
    have hdecode : ∀ c : S.γ,
        decodeBox (fun ν => ξ ⟨c, ν⟩)
          = MvPolynomial.monomial ν₀ 1 * rfun s₀ c := by
      intro c
      exact decodeBox_encode _
        (support_bound_of_totalDegree_le (hcofbound c))
    rw [show (∑ c, decodeBox (fun ν => ξ ⟨c, ν⟩) * S.at u₀ c)
        = ∑ c, (MvPolynomial.monomial ν₀ 1 * rfun s₀ c) * S.at u₀ c from
        Finset.sum_congr rfl fun c _ => by rw [hdecode c]]
    rw [← hcomb, MvPolynomial.coeff_monomial]
    by_cases hμμ' : μ = μ'
    · rw [if_pos (by rw [hμμ']), if_pos hμμ']
    · rw [if_neg, if_neg hμμ']
      intro hexp
      apply hμμ'
      apply Subtype.ext
      exact BoxIdx.exp_injective hexp
  -- coordinate vectors generate everything
  intro y
  have hy : y = ∑ μ, y μ • fun μ' => if μ = μ' then (1 : ℂ) else 0 := by
    funext μ'
    rw [Finset.sum_apply, Finset.sum_eq_single μ']
    · simp
    · intro μ _ hμ
      simp [hμ]
    · intro hmem
      exact absurd (Finset.mem_univ μ') hmem
  rw [hy]
  exact Submodule.sum_mem _ fun μ _ =>
    Submodule.smul_mem _ _ (hrange μ)

/-! ### Triviality of solutions at good parameters -/

/-- If the slice map is surjective at `u` (with positive slice degree),
the system has only the trivial solution at `u`. -/
theorem sol_trivial_of_surjective (S : ParamSystem σ) (u : ℂ)
    {B D : ℕ} (hD : 0 < D)
    (hs : Function.Surjective
      (((sliceMatrix S B D).map (Polynomial.eval u)).mulVecLin)) :
    ∀ P : σ → ℂ, S.Sol u P → P = 0 := by
  intro P hP
  funext s
  show P s = 0
  -- a slice certificate for the pure power `X_s^D` at `u`
  obtain ⟨ξ, hξ⟩ := hs (fun μ' => if powSlice s D hD = μ' then 1 else 0)
  rw [Matrix.mulVecLin_apply] at hξ
  set F : MvPolynomial σ ℂ :=
    ∑ c, decodeBox (fun ν => ξ ⟨c, ν⟩) * S.at u c with hF
  have hFcoeff : ∀ μ' : SliceIdx σ D,
      MvPolynomial.coeff μ'.1.exp F
        = if powSlice s D hD = μ' then 1 else 0 := by
    intro μ'
    rw [hF, ← sliceMatrix_mulVec]
    exact congrFun hξ μ'
  have hFmem : F ∈ Ideal.span (Set.range (S.at u)) := by
    rw [hF]
    exact Ideal.sum_mem _ fun c _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨c, rfl⟩)
  -- the degree-`D` homogeneous component of `F` is exactly `X_s^D`
  have hcomp : MvPolynomial.homogeneousComponent D F
      = MvPolynomial.monomial (Finsupp.single s D) 1 := by
    apply MvPolynomial.ext
    intro d
    rw [MvPolynomial.coeff_homogeneousComponent,
      MvPolynomial.coeff_monomial]
    by_cases hdeg : d.degree = D
    · have hdbound : ∀ t, d t ≤ D := by
        intro t
        calc d t ≤ ∑ t', d t' := Finset.single_le_sum
              (f := fun t' => d t') (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ t)
          _ = d.degree := (degree_eq_univ_sum d).symm
          _ = D := hdeg
      set μ' : SliceIdx σ D := ⟨fromExp d hdbound, by
        rw [← BoxIdx.degree_exp, fromExp_exp]
        exact hdeg⟩ with hμ'
      have hd_exp : μ'.1.exp = d := fromExp_exp d hdbound
      rw [if_pos hdeg, show d = μ'.1.exp from hd_exp.symm, hFcoeff μ']
      have hiff : (powSlice s D hD = μ')
          ↔ (Finsupp.single s D = μ'.1.exp) := by
        constructor
        · intro h
          rw [← h, powSlice_exp]
        · intro h
          apply Subtype.ext
          apply BoxIdx.exp_injective
          rw [powSlice_exp, h]
      by_cases hps : powSlice s D hD = μ'
      · rw [if_pos hps, if_pos (hiff.mp hps)]
      · rw [if_neg hps, if_neg (fun h => hps (hiff.mpr h))]
    · rw [if_neg hdeg, if_neg]
      intro hsingle
      apply hdeg
      rw [← hsingle, degree_eq_univ_sum, Finset.sum_eq_single s]
      · simp
      · intro t _ hts
        exact Finsupp.single_eq_of_ne hts
      · intro hmem
        exact absurd (Finset.mem_univ s) hmem
  -- the scaling family of evaluations vanishes; extract the `D`-coefficient
  have hT : D ≤ F.totalDegree := by
    have h1 : MvPolynomial.coeff (powSlice s D hD).1.exp F = 1 := by
      rw [hFcoeff]
      simp
    have hsupp : (powSlice s D hD).1.exp ∈ F.support := by
      rw [MvPolynomial.mem_support_iff, h1]
      exact one_ne_zero
    calc D = (powSlice s D hD).1.degSum := (powSlice s D hD).2.symm
      _ = (powSlice s D hD).1.exp.degree :=
          (BoxIdx.degree_exp (powSlice s D hD).1).symm
      _ = ∑ t ∈ (powSlice s D hD).1.exp.support, (powSlice s D hD).1.exp t :=
          rfl
      _ ≤ F.totalDegree := MvPolynomial.le_totalDegree hsupp
  set q : Polynomial ℂ := ∑ e ∈ Finset.range (F.totalDegree + 1),
    Polynomial.C (MvPolynomial.eval P (MvPolynomial.homogeneousComponent e F))
      * Polynomial.X ^ e with hq
  have hqeval : ∀ lam : ℂ, q.eval lam = 0 := by
    intro lam
    have hzero : MvPolynomial.eval (fun t => lam * P t) F = 0 :=
      S.eval_eq_zero_of_mem_span u (S.sol_smul u hP lam) hFmem
    have hdecomp : MvPolynomial.eval (fun t => lam * P t) F
        = ∑ e ∈ Finset.range (F.totalDegree + 1),
            lam ^ e * MvPolynomial.eval P
              (MvPolynomial.homogeneousComponent e F) := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent F]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro e _
      exact eval_smul_of_isHomogeneous _
        (MvPolynomial.homogeneousComponent_isHomogeneous e F) lam P
    rw [hq, Polynomial.eval_finsetSum]
    rw [hdecomp] at hzero
    rw [← hzero]
    apply Finset.sum_congr rfl
    intro e _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  have hq0 : q = 0 := Polynomial.zero_of_eval_zero q hqeval
  have hcoeffD : MvPolynomial.eval P
      (MvPolynomial.homogeneousComponent D F) = 0 := by
    have hc := congrArg (fun p => p.coeff D) hq0
    rw [hq] at hc
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single D] at hc
    · simpa using hc
    · intro e _ heD
      rw [if_neg (fun h => heD (by omega))]
      ring
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.mem_range]
      omega
  rw [hcomp, MvPolynomial.eval_monomial] at hcoeffD
  rw [Finsupp.prod_single_index (by rw [pow_zero])] at hcoeffD
  rw [one_mul] at hcoeffD
  exact (pow_eq_zero_iff hD.ne').mp hcoeffD

/-! ### The grand cofinite statement -/

/-- **Cofinite triviality** (SC-3 endpoint).  If a parametric homogeneous
system has only the trivial solution at one parameter, the set of
parameters where a nontrivial solution exists is finite. -/
theorem ParamSystem.cofinite_sol_trivial (S : ParamSystem σ) (u₀ : ℂ)
    (h0 : ∀ P : σ → ℂ, S.Sol u₀ P → P = 0) :
    {u : ℂ | ¬ ∀ P : σ → ℂ, S.Sol u P → P = 0}.Finite := by
  classical
  obtain ⟨B, D, hD, hs⟩ := exists_sliceMatrix_surjective S u₀ h0
  apply Set.Finite.subset (finite_not_surjective_eval (sliceMatrix S B D) u₀ hs)
  intro u hu
  by_contra hsurj
  rw [Set.mem_setOf_eq, not_not] at hsurj
  exact hu (sol_trivial_of_surjective S u hD hsurj)

end

end PhaseRetrieval
