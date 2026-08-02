/-
Openness of the separator property along a path (Campaign B, SC-1).

Paper source: Lemma `lem:strongcompletion`, first step — "the bad-separator
locus is Euclidean-closed: it is the image of a closed set under the
projection from the product of the compact real Grassmannian with the
parameter space".  We formalize exactly this compactness argument, reusing
the orthonormalization and Stiefel-compactness layers of Campaign A
(specialized to coefficient dimension `n+1`), and conclude the form needed
by the completion: along any continuous path starting at a separator, the
full separator property (side conditions and separation clause) persists on
a right neighborhood of the start.

No custom axioms.
-/
import PhaseRetrieval.ExtractionLimit

open Polynomial Filter
open scoped Topology

namespace PhaseRetrieval

noncomputable section

/-! ### Joint continuity of the secant form -/

/-- The secant form, evaluated along a continuously moving point and
continuously moving orthonormalized coefficient pair, is continuous.
Mirrors `continuous_rotatedDeltaCoeff` with a general point path. -/
theorem continuous_deltaPath {D : ℕ} {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (fun q : ℝ × CoeffPair D =>
      Delta (f q.1) (polyVec (coeffPairLeft q.2))
        (polyVec (coeffPairRight q.2))) := by
  have hz : Continuous (fun q : ℝ × CoeffPair D => f q.1) :=
    hf.comp continuous_fst
  have hzstar : Continuous (fun q : ℝ × CoeffPair D =>
      starRingEnd ℂ (f q.1)) := continuous_star.comp hz
  have hproj : ∀ k : Fin D, Continuous
      (fun v : CoeffEuclidean D => v k) := by
    intro k
    fun_prop
  have hleft : Continuous (fun q : ℝ × CoeffPair D =>
      ∑ k : Fin D, ((coeffPairLeft q.2 k : ℝ) : ℂ) * f q.1 ^ (k : ℕ)) := by
    apply continuous_finsetSum
    intro k _
    have hk : Continuous (fun q : ℝ × CoeffPair D => coeffPairLeft q.2 k) :=
      (hproj k).comp (continuous_fst.comp continuous_snd)
    exact (Complex.continuous_ofReal.comp hk).mul (hz.pow (k : ℕ))
  have hright : Continuous (fun q : ℝ × CoeffPair D =>
      ∑ k : Fin D, ((coeffPairRight q.2 k : ℝ) : ℂ)
        * (starRingEnd ℂ (f q.1)) ^ (k : ℕ)) := by
    apply continuous_finsetSum
    intro k _
    have hk : Continuous (fun q : ℝ × CoeffPair D => coeffPairRight q.2 k) :=
      (hproj k).comp (continuous_snd.comp continuous_snd)
    exact (Complex.continuous_ofReal.comp hk).mul (hzstar.pow (k : ℕ))
  unfold Delta
  simp only [evalC_polyVec]
  exact Complex.continuous_im.comp (hleft.mul hright)

/-! ### The separation clause survives limits (compactness) -/

/-- If a sequence of point lists converges and every member admits an
independent real pair of degree ≤ `n` killing all its secant forms, then
so does the limit list.  This is the paper's "bad-separator locus is
closed" via the compact Stiefel manifold. -/
theorem separation_clause_closed {n : ℕ}
    {Zs : ℕ → Fin (2 * n - 2) → ℂ} {Z : Fin (2 * n - 2) → ℂ}
    (htend : ∀ j, Tendsto (fun m => Zs m j) atTop (𝓝 (Z j)))
    (hfail : ∀ m, ∃ U V : Polynomial ℝ,
      U.natDegree ≤ n ∧ V.natDegree ≤ n ∧
      LinearIndependent ℝ ![U, V] ∧ ∀ j, Delta (Zs m j) U V = 0) :
    ∃ U V : Polynomial ℝ,
      U.natDegree ≤ n ∧ V.natDegree ≤ n ∧
      LinearIndependent ℝ ![U, V] ∧ ∀ j, Delta (Z j) U V = 0 := by
  classical
  -- coefficient vectors of the failing pairs
  choose Us Vs hUdeg hVdeg hlin hΔ using hfail
  set xs : ℕ → Fin (n + 1) → ℝ := fun m => fun i => (Us m).coeff i with hxs
  set ys : ℕ → Fin (n + 1) → ℝ := fun m => fun i => (Vs m).coeff i with hys
  have hxeq : ∀ m, polyVec (xs m) = Us m := fun m =>
    polyVec_coeff_of_natDegree_lt (Us m) (by have := hUdeg m; omega)
  have hyeq : ∀ m, polyVec (ys m) = Vs m := fun m =>
    polyVec_coeff_of_natDegree_lt (Vs m) (by have := hVdeg m; omega)
  have hlin' : ∀ m, LinearIndependent ℝ ![polyVec (xs m), polyVec (ys m)] := by
    intro m
    rw [hxeq, hyeq]
    exact hlin m
  -- normalized equations survive
  have hΔnorm : ∀ m, ∀ j, Delta (Zs m j)
      (polyVec (normalizedCoeff (xs m) (ys m) 0))
      (polyVec (normalizedCoeff (xs m) (ys m) 1)) = 0 := by
    intro m j
    apply delta_normalized_zero_of_delta_zero
    rw [hxeq, hyeq]
    exact hΔ m j
  -- compact extraction of the normalized pairs
  obtain ⟨p, hpmem, φ, hφ, hφtend⟩ :=
    normalizedPair_tendsto_subseq xs ys hlin'
  -- limit equations, one pattern point at a time
  have hlimit : ∀ j, Delta (Z j) (polyVec (coeffPairLeft p))
      (polyVec (coeffPairRight p)) = 0 := by
    intro j
    -- the moving-point/moving-pair function is continuous
    have hcont : Continuous (fun q : ℂ × CoeffPair (n + 1) =>
        Delta q.1 (polyVec (coeffPairLeft q.2))
          (polyVec (coeffPairRight q.2))) := by
      have hproj : ∀ k : Fin (n + 1), Continuous
          (fun v : CoeffEuclidean (n + 1) => v k) := by
        intro k
        fun_prop
      have hz : Continuous (fun q : ℂ × CoeffPair (n + 1) => q.1) :=
        continuous_fst
      have hzstar : Continuous (fun q : ℂ × CoeffPair (n + 1) =>
          starRingEnd ℂ q.1) := continuous_star.comp hz
      have hleft : Continuous (fun q : ℂ × CoeffPair (n + 1) =>
          ∑ k : Fin (n + 1),
            ((coeffPairLeft q.2 k : ℝ) : ℂ) * q.1 ^ (k : ℕ)) := by
        apply continuous_finsetSum
        intro k _
        have hk : Continuous
            (fun q : ℂ × CoeffPair (n + 1) => coeffPairLeft q.2 k) :=
          (hproj k).comp (continuous_fst.comp continuous_snd)
        exact (Complex.continuous_ofReal.comp hk).mul (hz.pow (k : ℕ))
      have hright : Continuous (fun q : ℂ × CoeffPair (n + 1) =>
          ∑ k : Fin (n + 1), ((coeffPairRight q.2 k : ℝ) : ℂ)
            * (starRingEnd ℂ q.1) ^ (k : ℕ)) := by
        apply continuous_finsetSum
        intro k _
        have hk : Continuous
            (fun q : ℂ × CoeffPair (n + 1) => coeffPairRight q.2 k) :=
          (hproj k).comp (continuous_snd.comp continuous_snd)
        exact (Complex.continuous_ofReal.comp hk).mul
          (hzstar.pow (k : ℕ))
      unfold Delta
      simp only [evalC_polyVec]
      exact Complex.continuous_im.comp (hleft.mul hright)
    have hzt : Tendsto (fun m => Zs (φ m) j) atTop (𝓝 (Z j)) :=
      (htend j).comp hφ.tendsto_atTop
    have hpt : Tendsto
        (fun m => normalizedPairPoint (xs (φ m)) (ys (φ m))) atTop
        (𝓝 p) := hφtend
    have hjoint : Tendsto (fun m =>
        (Zs (φ m) j, normalizedPairPoint (xs (φ m)) (ys (φ m)))) atTop
        (𝓝 (Z j, p)) := hzt.prodMk_nhds hpt
    have hval := (hcont.continuousAt (x := (Z j, p))).tendsto.comp hjoint
    have hzero : (fun m => Delta (Zs (φ m) j)
        (polyVec (coeffPairLeft (normalizedPairPoint (xs (φ m)) (ys (φ m)))))
        (polyVec (coeffPairRight
          (normalizedPairPoint (xs (φ m)) (ys (φ m)))))) =
        fun _ => (0 : ℝ) := by
      funext m
      exact hΔnorm (φ m) j
    rw [show (fun m =>
        (Zs (φ m) j, normalizedPairPoint (xs (φ m)) (ys (φ m)))) =
        fun m => (Zs (φ m) j,
          normalizedPairPoint (xs (φ m)) (ys (φ m))) from rfl] at hjoint
    have hval' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
        (𝓝 (Delta (Z j) (polyVec (coeffPairLeft p))
          (polyVec (coeffPairRight p)))) := by
      have := hval
      rwa [show ((fun q : ℂ × CoeffPair (n + 1) =>
          Delta q.1 (polyVec (coeffPairLeft q.2))
            (polyVec (coeffPairRight q.2))) ∘
          (fun m => (Zs (φ m) j,
            normalizedPairPoint (xs (φ m)) (ys (φ m))))) =
          fun _ : ℕ => (0 : ℝ) from funext fun m => hΔnorm (φ m) j] at this
    exact tendsto_nhds_unique hval' tendsto_const_nhds
  refine ⟨polyVec (coeffPairLeft p), polyVec (coeffPairRight p),
    polyVec_natDegree_le _ |>.trans (by omega),
    polyVec_natDegree_le _ |>.trans (by omega),
    polyVec_pair_linearIndependent_of_mem hpmem, hlimit⟩

/-! ### The separator property on a right neighborhood along a path -/

/-- Convex-combination path between two point lists. -/
def pathZ {N : ℕ} (Z₀ Z₁ : Fin N → ℂ) (u : ℝ) : Fin N → ℂ :=
  fun j => (1 - u) • Z₀ j + u • Z₁ j

@[simp] lemma pathZ_zero {N : ℕ} (Z₀ Z₁ : Fin N → ℂ) :
    pathZ Z₀ Z₁ 0 = Z₀ := by
  funext j
  simp [pathZ]

lemma continuous_pathZ_coord {N : ℕ} (Z₀ Z₁ : Fin N → ℂ) (j : Fin N) :
    Continuous (fun u : ℝ => pathZ Z₀ Z₁ u j) := by
  unfold pathZ
  fun_prop

/-- **Separator persistence along a path** (paper `lem:strongcompletion`,
step 1).  If the start of a path is a separator, the whole separator
property holds for all sufficiently small nonnegative parameters. -/
theorem isSeparator_path_eventually {n : ℕ}
    {Z₀ Z₁ : Fin (2 * n - 2) → ℂ} (hsep : IsSeparator n Z₀) :
    ∃ ε > (0 : ℝ), ∀ u : ℝ, 0 ≤ u → u < ε →
      IsSeparator n (pathZ Z₀ Z₁ u) := by
  classical
  obtain ⟨him, hdist, hclause⟩ := hsep
  -- side conditions hold eventually (each is an open condition at u = 0)
  have hside : ∀ᶠ u in 𝓝 (0 : ℝ),
      (∀ j, (pathZ Z₀ Z₁ u j).im ≠ 0) ∧
      (∀ j k, j ≠ k → pathZ Z₀ Z₁ u j ≠ pathZ Z₀ Z₁ u k ∧
        pathZ Z₀ Z₁ u j ≠ starRingEnd ℂ (pathZ Z₀ Z₁ u k)) := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ j, (pathZ Z₀ Z₁ u j).im ≠ 0 := by
      rw [eventually_all]
      intro j
      have hc : Continuous (fun u : ℝ => (pathZ Z₀ Z₁ u j).im) :=
        Complex.continuous_im.comp (continuous_pathZ_coord Z₀ Z₁ j)
      have h0 : (pathZ Z₀ Z₁ 0 j).im ≠ 0 := by
        rw [pathZ_zero]
        exact him j
      exact hc.continuousAt.eventually_ne (by rwa [pathZ_zero] at h0 ⊢)
    have h2 : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ j k, j ≠ k →
        pathZ Z₀ Z₁ u j ≠ pathZ Z₀ Z₁ u k ∧
        pathZ Z₀ Z₁ u j ≠ starRingEnd ℂ (pathZ Z₀ Z₁ u k) := by
      rw [eventually_all]
      intro j
      rw [eventually_all]
      intro k
      rcases eq_or_ne j k with rfl | hjk
      · exact Eventually.of_forall fun _ h => absurd rfl h
      · have hcjk : Continuous (fun u : ℝ =>
            pathZ Z₀ Z₁ u j - pathZ Z₀ Z₁ u k) :=
          (continuous_pathZ_coord Z₀ Z₁ j).sub
            (continuous_pathZ_coord Z₀ Z₁ k)
        have hcconj : Continuous (fun u : ℝ =>
            pathZ Z₀ Z₁ u j - starRingEnd ℂ (pathZ Z₀ Z₁ u k)) :=
          (continuous_pathZ_coord Z₀ Z₁ j).sub
            (continuous_star.comp (continuous_pathZ_coord Z₀ Z₁ k))
        have hne1 : pathZ Z₀ Z₁ 0 j - pathZ Z₀ Z₁ 0 k ≠ 0 := by
          rw [pathZ_zero]
          exact sub_ne_zero.mpr (hdist j k hjk).1
        have hne2 : pathZ Z₀ Z₁ 0 j
            - starRingEnd ℂ (pathZ Z₀ Z₁ 0 k) ≠ 0 := by
          rw [pathZ_zero]
          exact sub_ne_zero.mpr (hdist j k hjk).2
        have he1 := hcjk.continuousAt.eventually_ne hne1
        have he2 := hcconj.continuousAt.eventually_ne hne2
        filter_upwards [he1, he2] with u hu1 hu2
        intro _
        exact ⟨sub_ne_zero.mp hu1, sub_ne_zero.mp hu2⟩
    filter_upwards [h1, h2] with u hu1 hu2
    exact ⟨hu1, hu2⟩
  obtain ⟨ε₁, hε₁, hballside⟩ := Metric.eventually_nhds_iff.mp hside
  -- separation clause holds on a right neighborhood, by compactness
  by_cases hcl : ∃ ε > (0 : ℝ), ∀ u : ℝ, 0 ≤ u → u < ε →
      ∀ U V : Polynomial ℝ, U.natDegree ≤ n → V.natDegree ≤ n →
        (∀ j, Delta (pathZ Z₀ Z₁ u j) U V = 0) →
        ¬ LinearIndependent ℝ ![U, V]
  · obtain ⟨ε₂, hε₂, hballcl⟩ := hcl
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
    intro u hu0 huε
    have huball : dist u (0 : ℝ) < ε₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu0]
      exact lt_of_lt_of_le huε (min_le_left _ _)
    obtain ⟨hs1, hs2⟩ := hballside huball
    exact ⟨hs1, hs2,
      hballcl u hu0 (lt_of_lt_of_le huε (min_le_right _ _))⟩
  · -- otherwise a failing sequence converges to `Z₀` — contradiction
    exfalso
    push_neg at hcl
    have hchoice : ∀ m : ℕ, ∃ u : ℝ, 0 ≤ u ∧ u < 1 / (m + 1) ∧
        ∃ U V : Polynomial ℝ, U.natDegree ≤ n ∧ V.natDegree ≤ n ∧
          LinearIndependent ℝ ![U, V] ∧
          ∀ j, Delta (pathZ Z₀ Z₁ u j) U V = 0 := by
      intro m
      obtain ⟨u, hu0, huε, U, V, hU, hV, hΔ, hlin⟩ :=
        hcl (1 / (m + 1)) (by positivity)
      exact ⟨u, hu0, huε, U, V, hU, hV, hlin, hΔ⟩
    choose us hus0 husε hfails using hchoice
    have hutend : Tendsto us atTop (𝓝 0) := by
      apply squeeze_zero hus0 (fun m => le_of_lt (husε m))
      exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hztend : ∀ j, Tendsto (fun m => pathZ Z₀ Z₁ (us m) j) atTop
        (𝓝 (Z₀ j)) := by
      intro j
      have := ((continuous_pathZ_coord Z₀ Z₁ j).continuousAt
        (x := (0 : ℝ))).tendsto.comp hutend
      rwa [show pathZ Z₀ Z₁ 0 j = Z₀ j by rw [pathZ_zero]] at this
    obtain ⟨U, V, hU, hV, hlin, hΔ⟩ :=
      separation_clause_closed hztend hfails
    exact hclause U V hU hV hΔ hlin

end

end PhaseRetrieval
