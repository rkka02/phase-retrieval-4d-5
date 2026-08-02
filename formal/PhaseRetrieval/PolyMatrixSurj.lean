/-
Surjectivity of a polynomial family of matrices off finitely many
parameters (Campaign B, SC-3, the elimination engine).

If a matrix with entries in `ℂ[u]` is surjective (as a linear map) at one
parameter value, then it is surjective at all but finitely many parameter
values: a spanning subfamily of columns at the good parameter yields a
square submatrix with nonzero determinant there; that determinant is a
one-variable polynomial, hence has finitely many roots; away from the
roots the submatrix is invertible and the columns still span.

No custom axioms.
-/
import PhaseRetrieval.Defs

open Polynomial Matrix

namespace PhaseRetrieval

noncomputable section

variable {ι' ι : Type*} [Fintype ι'] [Fintype ι] [DecidableEq ι']
  [DecidableEq ι]

omit [Fintype ι'] [DecidableEq ι'] [DecidableEq ι] in
/-- A matrix–vector product is the linear combination of columns. -/
private lemma mulVec_eq_sum_cols (A : Matrix ι' ι ℂ) (v : ι → ℂ) :
    A.mulVec v = ∑ j : ι, v j • (fun i => A i j) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- A square matrix over a field with linearly independent columns has
nonzero determinant. -/
private lemma det_ne_zero_of_linearIndependent_cols
    {A : Matrix ι' ι' ℂ}
    (h : LinearIndependent ℂ (fun j => (fun i => A i j))) :
    A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv0
  have hcomb : ∑ j : ι', v j • (fun i => A i j) = 0 := by
    rw [← mulVec_eq_sum_cols]
    exact hv
  have hzero := Fintype.linearIndependent_iff.mp h v hcomb
  funext j
  exact hzero j

/-- An invertible square submatrix on an injectively chosen set of columns
makes the full matrix surjective. -/
private lemma surjective_of_submatrix_isUnit (A : Matrix ι' ι ℂ)
    (g : ι' → ι) (_hg : Function.Injective g)
    (hdet : IsUnit (A.submatrix id g).det) :
    Function.Surjective (A.mulVecLin) := by
  intro y
  set Q : Matrix ι' ι' ℂ := A.submatrix id g with hQ
  set x : ι' → ℂ := Q⁻¹.mulVec y with hx
  have hQv : Q.mulVec x = y := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  refine ⟨fun j => ∑ i : ι', if j = g i then x i else 0, ?_⟩
  rw [Matrix.mulVecLin_apply]
  funext p
  rw [← congrFun hQv p]
  show ∑ j : ι, A p j * (∑ i : ι', if j = g i then x i else 0)
      = ∑ i : ι', Q p i * x i
  have hswap : ∀ j : ι, A p j * (∑ i : ι', if j = g i then x i else 0)
      = ∑ i : ι', if j = g i then A p j * x i else 0 := by
    intro j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_ite, mul_zero]
  simp_rw [hswap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq' Finset.univ (g i) (fun j => A p j * x i)]
  simp [hQ]

/-- **Cofinite surjectivity.**  If the evaluation of a `ℂ[u]`-matrix at one
point is surjective, the set of parameters where the evaluation fails to be
surjective is finite. -/
theorem finite_not_surjective_eval (M : Matrix ι' ι (Polynomial ℂ))
    (u₀ : ℂ)
    (h1 : Function.Surjective ((M.map (Polynomial.eval u₀)).mulVecLin)) :
    {u : ℂ | ¬ Function.Surjective
      ((M.map (Polynomial.eval u)).mulVecLin)}.Finite := by
  classical
  set A : Matrix ι' ι ℂ := M.map (Polynomial.eval u₀) with hA
  have hspan : Submodule.span ℂ
      (Set.range (fun j => (fun i => A i j))) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨v, hv⟩ := h1 y
    rw [Matrix.mulVecLin_apply] at hv
    rw [← hv, mulVec_eq_sum_cols]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨t, hts, htspan, htlin⟩ :=
    exists_linearIndependent ℂ (Set.range (fun j => (fun i => A i j)))
  rw [hspan] at htspan
  have htfin : t.Finite := Set.Finite.subset (Set.finite_range _) hts
  haveI : Fintype t := htfin.fintype
  have htbasis : Module.Basis t ℂ (ι' → ℂ) :=
    Module.Basis.mk htlin (by
      rw [Subtype.range_coe]
      exact le_of_eq htspan.symm)
  have hcard : Fintype.card t = Fintype.card ι' := by
    rw [← Module.finrank_eq_card_basis htbasis, Module.finrank_pi]
  have hchoice : ∀ v : t, ∃ j : ι, (fun i => A i j) = (v : ι' → ℂ) :=
    fun v => hts v.2
  choose f hf using hchoice
  have hfinj : Function.Injective f := by
    intro v w hvw
    have heq : (v : ι' → ℂ) = (w : ι' → ℂ) := by
      rw [← hf v, ← hf w, hvw]
    exact Subtype.ext heq
  obtain ⟨e⟩ : Nonempty (ι' ≃ t) := ⟨(Fintype.equivOfCardEq hcard).symm⟩
  set g : ι' → ι := fun i => f (e i) with hg
  have hginj : Function.Injective g :=
    fun a b hab => e.injective (hfinj hab)
  have hQcols : LinearIndependent ℂ
      (fun j => (fun i => (A.submatrix id g) i j)) := by
    have hfam : (fun j => (fun i => (A.submatrix id g) i j))
        = (fun v : t => (v : ι' → ℂ)) ∘ e := by
      funext j
      simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply, hg]
      rw [hf (e j)]
    rw [hfam]
    exact htlin.comp e e.injective
  have hdet1 : (A.submatrix id g).det ≠ 0 :=
    det_ne_zero_of_linearIndependent_cols hQcols
  set D : Polynomial ℂ := (M.submatrix id g).det with hD
  have hDeval : ∀ u : ℂ,
      D.eval u = ((M.map (Polynomial.eval u)).submatrix id g).det := by
    intro u
    have h1' : D.eval u = ((M.submatrix id g).map
        (Polynomial.evalRingHom u)).det := by
      rw [hD]
      rw [show Polynomial.eval u (M.submatrix id g).det
          = Polynomial.evalRingHom u (M.submatrix id g).det from rfl]
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
    rw [h1']
    congr 1
  have hD0 : D ≠ 0 := by
    intro h0
    apply hdet1
    have hu₀ := hDeval u₀
    rw [h0] at hu₀
    simpa [hA] using hu₀.symm
  apply Set.Finite.subset (Polynomial.finite_setOf_isRoot hD0)
  intro u hu
  by_contra hroot
  apply hu
  have hdetu : IsUnit ((M.map (Polynomial.eval u)).submatrix id g).det := by
    rw [← hDeval u]
    exact Ne.isUnit fun h0 => hroot h0
  exact surjective_of_submatrix_isUnit _ g hginj hdetu

end

end PhaseRetrieval
