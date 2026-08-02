/-
Algebraic assembly of the limit data in the even-resonance escape.

This module separates the genuinely analytic task from the final
contradiction.  Once compactness and the finite evaluation estimate produce
an orthonormal limit pair, a correction polynomial `Rt`, resonant vanishing,
and the first-order relation below, every remaining step is kernel-checked
polynomial algebra.

No project-specific axioms are used here.
-/
import PhaseRetrieval.JetIdentity
import PhaseRetrieval.EvenEscape

open Polynomial

namespace PhaseRetrieval

noncomputable section

/-- The two signs of a nonzero paired sample force both the correction value
and the first jet to vanish, provided the first jet is even in the sample
parameter. -/
lemma paired_limit_values_vanish
    (Rt : Polynomial ℝ) (J : ℝ → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hpos : (m : ℝ) * Rt.eval ((m : ℝ) ^ 2) = J (m : ℝ))
    (hneg : (-(m : ℝ)) * Rt.eval ((m : ℝ) ^ 2) = J (-(m : ℝ)))
    (heven : J (-(m : ℝ)) = J (m : ℝ)) :
    Rt.eval ((m : ℝ) ^ 2) = 0 ∧ J (m : ℝ) = 0 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [heven] at hneg
  have hRt : Rt.eval ((m : ℝ) ^ 2) = 0 := by
    nlinarith
  refine ⟨hRt, ?_⟩
  rw [← hpos, hRt, mul_zero]

/-- **Algebraic endpoint of paper Theorem 4.3, Steps 1--5.**

The hypotheses are precisely the output still required from the compactness
and interpolation part of the extraction:

* a coefficient-bounded independent limit pair `x,y`;
* vanishing of all resonant values;
* a polynomial `Rt` of degree at most `d-2`;
* the divided first-order relation `s Rt(s²) = jetCoeff(x,y,s)`, but only at
  the paired sample points `±1, …, ±(d-3)` of the escape pattern.

The restriction to the pattern is essential: the compactness argument produces
one limit equation per pattern point, and the unrestricted `∀ s : ℝ` form is
not available — it would already force `jetCoeff x y ≡ 0`, which is the
conclusion being derived rather than a hypothesis.

The exact jet identity supplies the lower Wronskian formula.  Comparing the
relations at `m` and `-m` makes both terms vanish separately, so the already
formalized counting theorem `escape_algebraic` yields the contradiction. -/
theorem escape_contradiction_of_limit_data
    (d : ℕ) (hd : 4 ≤ d) (hev : Even d)
    (x y : Fin d → ℝ) (Rt : Polynomial ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hlin : LinearIndependent ℝ ![polyVec x, polyVec y])
    (hres : ∀ s : ℝ, resVal x y s = 0)
    (hRt : Rt.natDegree ≤ d - 2)
    (hlimit : ∀ m : ℕ, 1 ≤ m → m ≤ d - 3 →
      ((m : ℝ) * Rt.eval ((m : ℝ) ^ 2) = jetCoeff x y (m : ℝ)) ∧
      ((-(m : ℝ)) * Rt.eval ((m : ℝ) ^ 2) = jetCoeff x y (-(m : ℝ)))) :
    False := by
  obtain ⟨hp, E, F, N, hfx, hfy, hcop, hlinEF, hbudget,
      hNne, hNdeg, hNnn, hNval⟩ := kernel_data x y hlin hres
  let b : ℕ := hp.natDegree
  let k : ℕ := max E.natDegree F.natDegree
  apply escape_algebraic d hd hev b k N E F Rt
  · simpa [b, k] using hbudget
  · exact hNne
  · simpa [b] using hNdeg
  · exact hNnn
  · exact le_max_left _ _
  · exact le_max_right _ _
  · exact hcop
  · exact hlinEF
  · exact hRt
  · intro m hm1 hm2
    have hJpos := jet_identity x y hx hy hp E F N hfx hfy hNval (m : ℝ)
    have hJneg := jet_identity x y hx hy hp E F N hfx hfy hNval (-(m : ℝ))
    have hJeven : jetCoeff x y (-(m : ℝ)) = jetCoeff x y (m : ℝ) := by
      rw [hJneg, hJpos]
      simp only [neg_sq]
    obtain ⟨hrelpos, hrelneg⟩ := hlimit m hm1 hm2
    obtain ⟨hRt0, hJ0⟩ := paired_limit_values_vanish Rt
      (jetCoeff x y) m hm1 hrelpos hrelneg hJeven
    have hJprod :
        -2 * (m : ℝ) ^ 2 * N.eval ((m : ℝ) ^ 2)
            * (Polynomial.derivative E * F
              - E * Polynomial.derivative F).eval (-((m : ℝ) ^ 2)) = 0 := by
      rw [hJ0] at hJpos
      exact hJpos.symm
    have hWval :
        2 * (m : ℝ) ^ 2 * N.eval ((m : ℝ) ^ 2)
            * (wronskian E F).eval (-((m : ℝ) ^ 2)) = 0 := by
      calc
        2 * (m : ℝ) ^ 2 * N.eval ((m : ℝ) ^ 2)
              * (wronskian E F).eval (-((m : ℝ) ^ 2)) =
            -2 * (m : ℝ) ^ 2 * N.eval ((m : ℝ) ^ 2)
              * (Polynomial.derivative E * F
                - E * Polynomial.derivative F).eval (-((m : ℝ) ^ 2)) := by
          simp [wronskian, Polynomial.eval_sub, Polynomial.eval_mul]
          ring
        _ = 0 := hJprod
    constructor <;> simp [hRt0, hWval]

end

end PhaseRetrieval