/-
Compactness of the ordered orthonormal two-frame space.

The ambient coefficient space is finite-dimensional Euclidean space.  We
realize the Stiefel space as a closed subset of the unit ball in a product,
then use ordinary sequential compactness.

No project-specific axioms are used here.
-/
import PhaseRetrieval.Orthonormalization
import Mathlib.Topology.MetricSpace.Sequences

open Filter
open scoped Topology

namespace PhaseRetrieval

noncomputable section

/-- Ordered pair of Euclidean coefficient vectors. -/
abbrev CoeffPair (d : ℕ) := CoeffEuclidean d × CoeffEuclidean d

/-- The Stiefel set of ordered orthonormal coefficient pairs. -/
def orthonormalPairSet (d : ℕ) : Set (CoeffPair d) :=
  {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ inner ℝ p.1 p.2 = 0}

/-- The orthonormal-pair equations define a closed set. -/
theorem orthonormalPairSet_isClosed (d : ℕ) :
    IsClosed (orthonormalPairSet d) := by
  have h₁ : IsClosed {p : CoeffPair d | ‖p.1‖ = 1} :=
    isClosed_eq (continuous_norm.comp continuous_fst) continuous_const
  have h₂ : IsClosed {p : CoeffPair d | ‖p.2‖ = 1} :=
    isClosed_eq (continuous_norm.comp continuous_snd) continuous_const
  have h₃ : IsClosed {p : CoeffPair d | inner ℝ p.1 p.2 = 0} :=
    isClosed_eq continuous_inner continuous_const
  simpa [orthonormalPairSet, Set.setOf_and] using h₁.inter (h₂.inter h₃)

/-- Every orthonormal pair lies in the product unit ball. -/
theorem orthonormalPairSet_subset_closedBall (d : ℕ) :
    orthonormalPairSet d ⊆ Metric.closedBall 0 1 := by
  intro p hp
  rcases hp with ⟨h₁, h₂, _⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, h₁, h₂]
  norm_num

/-- The ordered orthonormal two-frame space is compact. -/
theorem orthonormalPairSet_isCompact (d : ℕ) :
    IsCompact (orthonormalPairSet d) := by
  exact (isCompact_closedBall (0 : CoeffPair d) 1).of_isClosed_subset
    (orthonormalPairSet_isClosed d)
    (orthonormalPairSet_subset_closedBall d)

/-- Package a normalized pair as a point of the product coefficient space. -/
def normalizedPairPoint {d : ℕ} (x y : Fin d → ℝ) : CoeffPair d :=
  (normalizedEuclidean x y 0, normalizedEuclidean x y 1)

/-- A normalized independent pair belongs to the Stiefel set. -/
theorem normalizedPairPoint_mem {d : ℕ} (x y : Fin d → ℝ)
    (hlin : LinearIndependent ℝ ![polyVec x, polyVec y]) :
    normalizedPairPoint x y ∈ orthonormalPairSet d := by
  have horth := normalizedEuclidean_orthonormal x y hlin
  refine ⟨horth.1 0, horth.1 1, ?_⟩
  exact horth.2 (by decide : (0 : Fin 2) ≠ 1)

/-- Every sequence of normalized independent polynomial pairs has a
convergent subsequence whose limit is again an ordered orthonormal pair. -/
theorem normalizedPair_tendsto_subseq {d : ℕ}
    (x y : ℕ → Fin d → ℝ)
    (hlin : ∀ n, LinearIndependent ℝ ![polyVec (x n), polyVec (y n)]) :
    ∃ p ∈ orthonormalPairSet d, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      Tendsto (fun n => normalizedPairPoint (x (φ n)) (y (φ n)))
        atTop (𝓝 p) := by
  exact (orthonormalPairSet_isCompact d).tendsto_subseq
    (fun n => normalizedPairPoint_mem (x n) (y n) (hlin n))

end

end PhaseRetrieval