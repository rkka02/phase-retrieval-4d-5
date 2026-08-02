/-
Exact algebraic and differential lemmas for the first-jet part of the even escape.

The main theorem `jet_identity` replaces the paper's first-jet black box by
an exact derivative computation.  The proof differentiates finite sums,
uses the already formalized square-pullback identity, and evaluates the
lower derivative through the Euler operator `X·d/dX`.

No custom axioms are used here.
-/
import PhaseRetrieval.Extraction
import PhaseRetrieval.Doubling

open Polynomial

namespace PhaseRetrieval

noncomputable section

/-- Recover a polynomial of degree strictly below `d` from its first `d`
coefficients. -/
theorem polyVec_coeff_of_natDegree_lt {d : ℕ} (p : Polynomial ℝ)
    (hp : p.natDegree < d) :
    polyVec (fun i : Fin d ↦ p.coeff i) = p := by
  ext n
  by_cases hn : n < d
  · let i : Fin d := ⟨n, hn⟩
    simpa [i] using
      (polyVec_coeff_lt (fun j : Fin d ↦ p.coeff j) i)
  · have hdn : d ≤ n := Nat.le_of_not_gt hn
    rw [polyVec_coeff_ge _ hdn]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_le hdn)).symm

/-- A secant form at a real point is zero. -/
theorem delta_ofReal_zero (r : ℝ) (U V : Polynomial ℝ) :
    Delta (r : ℂ) U V = 0 := by
  simp [Delta, evalC_ofReal]

/-- Squaring an imaginary point produces the corresponding negative real
point. -/
lemma I_mul_ofReal_sq (s : ℝ) :
    (Complex.I * (s : ℂ)) ^ 2 = ((-(s ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [pow_two]

/-- Squaring a point on the rotating line doubles the angle and squares the
real line parameter. -/
lemma exp_mul_I_mul_ofReal_sq (φ s : ℝ) :
    (Complex.exp ((φ : ℂ) * Complex.I) * (s : ℂ)) ^ 2 =
      Complex.exp ((((2 * φ : ℝ) : ℂ) * Complex.I)) * ((s ^ 2 : ℝ) : ℂ) := by
  rw [mul_pow, pow_two (Complex.exp _), ← Complex.exp_add]
  have harg :
      (φ : ℂ) * Complex.I + (φ : ℂ) * Complex.I =
        ((2 * φ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  norm_num

/-- The half-turn factorization `U = h E(t²)`, `V = h F(t²)` makes the
resonant value vanish, without any extra hypothesis. -/
theorem resVal_eq_zero_of_sq_factor {d : ℕ} (x y : Fin d → ℝ)
    (hp E F : Polynomial ℝ)
    (hfx : polyVec x = hp * E.comp (Polynomial.X ^ 2))
    (hfy : polyVec y = hp * F.comp (Polynomial.X ^ 2))
    (s : ℝ) :
    resVal x y s = 0 := by
  rw [resVal_eq_delta_I, hfx, hfy, delta_sq_factor,
    I_mul_ofReal_sq, delta_ofReal_zero, mul_zero]

/-- Difference between the two coefficient indices, viewed as a real
frequency.  Naming it keeps all trigonometric expressions parser-safe. -/
def indexDiff {d : ℕ} (k l : Fin d) : ℝ :=
  ((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)

/-- Derivative coefficient of `sinSum` at an arbitrary angle. -/
def jetAt {d : ℕ} (φ : ℝ) (x y : Fin d → ℝ) (s : ℝ) : ℝ :=
  ∑ k : Fin d, ∑ l : Fin d,
    x k * y l * s ^ ((k : ℕ) + (l : ℕ))
      * (indexDiff k l * Real.cos (indexDiff k l * φ))

@[simp] theorem jetAt_pi_div_two {d : ℕ} (x y : Fin d → ℝ) (s : ℝ) :
    jetAt (Real.pi / 2) x y s = jetCoeff x y s := rfl

/-- The finite sine sum has the expected derivative, term by term. -/
theorem sinSum_hasDerivAt {d : ℕ} (φ : ℝ) (x y : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ sinSum θ x y s) (jetAt φ x y s) φ := by
  unfold sinSum jetAt indexDiff
  refine HasDerivAt.fun_sum ?_
  intro k _
  refine HasDerivAt.fun_sum ?_
  intro l _
  let c : ℝ := x k * y l * s ^ ((k : ℕ) + (l : ℕ))
  let m : ℝ := ((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)
  have hlinear : HasDerivAt (fun θ : ℝ ↦ m * θ) m φ := by
    exact hasDerivAt_const_mul (x := φ) m
  have hsin : HasDerivAt (fun θ : ℝ ↦ Real.sin (m * θ))
      (m * Real.cos (m * φ)) φ := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (m * φ)).comp φ hlinear
  simpa [c, m, mul_assoc] using hsin.const_mul c

/-- Evaluation of a coefficient-vector polynomial over `ℝ`. -/
lemma eval_polyVec {d : ℕ} (z : ℝ) (x : Fin d → ℝ) :
    (polyVec x).eval z = ∑ k : Fin d, x k * z ^ (k : ℕ) := by
  unfold polyVec
  rw [Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp

/-- Euler derivative `X p'` of a coefficient-vector polynomial. -/
lemma eval_X_mul_derivative_polyVec {d : ℕ} (z : ℝ) (x : Fin d → ℝ) :
    (Polynomial.X * Polynomial.derivative (polyVec x)).eval z =
      ∑ k : Fin d, ((k : ℕ) : ℝ) * x k * z ^ (k : ℕ) := by
  unfold polyVec
  rw [map_sum, Finset.mul_sum, Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Polynomial.derivative_C_mul_X_pow]
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_pow]
  by_cases hk : (k : ℕ) = 0
  · simp [hk]
  · have hsucc : (k : ℕ) = ((k : ℕ) - 1) + 1 := by omega
    rw [hsucc, pow_succ]
    push_cast
    ring

/-- The parity sign occurring at angle `π`. -/
lemma cos_nat_sub_nat_mul_pi (k l : ℕ) :
    Real.cos (((k : ℝ) - (l : ℝ)) * Real.pi) =
      (-1 : ℝ) ^ (k + l) := by
  rw [sub_mul, Real.cos_sub]
  simp [Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, pow_add]

/-- Closed form of the derivative at the half-turn. -/
theorem jetAt_pi_eq_wronskian {d : ℕ} (x y : Fin d → ℝ) (t : ℝ) :
    jetAt Real.pi x y t =
      (-t) * (Polynomial.derivative (polyVec x) * polyVec y
        - polyVec x * Polynomial.derivative (polyVec y)).eval (-t) := by
  calc
    jetAt Real.pi x y t =
        ∑ k : Fin d, ∑ l : Fin d,
          ((((k : ℕ) : ℝ) * x k * (-t) ^ (k : ℕ))
              * (y l * (-t) ^ (l : ℕ))
            - (x k * (-t) ^ (k : ℕ))
              * (((l : ℕ) : ℝ) * y l * (-t) ^ (l : ℕ))) := by
      unfold jetAt indexDiff
      refine Finset.sum_congr rfl ?_
      intro k _
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [cos_nat_sub_nat_mul_pi, neg_pow, pow_add]
      ring
    _ = (∑ k : Fin d, ((k : ℕ) : ℝ) * x k * (-t) ^ (k : ℕ))
          * (∑ l : Fin d, y l * (-t) ^ (l : ℕ))
        - (∑ k : Fin d, x k * (-t) ^ (k : ℕ))
          * (∑ l : Fin d, ((l : ℕ) : ℝ) * y l * (-t) ^ (l : ℕ)) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [← Finset.sum_sub_distrib]
    _ = ((Polynomial.X * Polynomial.derivative (polyVec x)) * polyVec y
          - polyVec x * (Polynomial.X * Polynomial.derivative (polyVec y))).eval (-t) := by
      rw [← eval_X_mul_derivative_polyVec (-t) x,
        ← eval_polyVec (-t) y, ← eval_polyVec (-t) x,
        ← eval_X_mul_derivative_polyVec (-t) y]
      simp [Polynomial.eval_sub, Polynomial.eval_mul]
    _ = (-t) * (Polynomial.derivative (polyVec x) * polyVec y
          - polyVec x * Polynomial.derivative (polyVec y)).eval (-t) := by
      simp [Polynomial.eval_sub, Polynomial.eval_mul]
      ring

/-- At angle `π` every secant value is taken at a real point, hence vanishes. -/
theorem sinSum_pi_eq_zero {d : ℕ} (x y : Fin d → ℝ) (t : ℝ) :
    sinSum Real.pi x y t = 0 := by
  rw [← delta_eq_sinSum, Complex.exp_pi_mul_I]
  simpa using delta_ofReal_zero (-t) (polyVec x) (polyVec y)

/-- The norm-square factor in `delta_sq_factor` is differentiable along a
rotating real line.  Its derivative is intentionally left unnamed: at the
half-turn it is multiplied by a vanishing lower secant factor. -/
theorem differentiableAt_normSq_evalC_rotating (hp : Polynomial ℝ)
    (s φ : ℝ) :
    DifferentiableAt ℝ
      (fun θ : ℝ ↦ Complex.normSq
        (evalC (Complex.exp ((θ : ℂ) * Complex.I) * (s : ℂ)) hp)) φ := by
  let z : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I) * (s : ℂ)
  have hcast : DifferentiableAt ℝ (fun θ : ℝ ↦ (θ : ℂ)) φ :=
    Complex.ofRealCLM.differentiableAt
  have harg : DifferentiableAt ℝ (fun θ : ℝ ↦ (θ : ℂ) * Complex.I) φ :=
    hcast.mul_const Complex.I
  have hz : DifferentiableAt ℝ z φ := by
    dsimp [z]
    exact harg.cexp.mul_const (s : ℂ)
  have hevalC : DifferentiableAt ℂ (fun w : ℂ ↦ evalC w hp) (z φ) := by
    simpa [evalC, Polynomial.aeval_def] using
      (hp.map (algebraMap ℝ ℂ)).differentiableAt
  have heval : DifferentiableAt ℝ (fun θ : ℝ ↦ evalC (z θ) hp) φ :=
    hevalC.restrictScalars ℝ |>.comp φ hz
  simpa [z, Complex.normSq_eq_norm_sq] using heval.norm_sq ℂ

/-- Exact factorization of the rotating sine sum after a square pullback. -/
theorem sinSum_sq_factor {d n : ℕ} (φ s : ℝ)
    (x y : Fin d → ℝ) (e f : Fin n → ℝ)
    (hp E F : Polynomial ℝ)
    (hfx : polyVec x = hp * E.comp (Polynomial.X ^ 2))
    (hfy : polyVec y = hp * F.comp (Polynomial.X ^ 2))
    (he : polyVec e = E) (hf : polyVec f = F) :
    sinSum φ x y s =
      Complex.normSq
          (evalC (Complex.exp ((φ : ℂ) * Complex.I) * (s : ℂ)) hp)
        * sinSum (2 * φ) e f (s ^ 2) := by
  rw [← delta_eq_sinSum, hfx, hfy, delta_sq_factor,
    exp_mul_I_mul_ofReal_sq, ← he, ← hf, delta_eq_sinSum]

/-- **Exact first-jet identity (paper Lemma 4.2).**  This proof uses
uniqueness of the ordinary derivative.  It avoids an asymptotic black box:
the finite sine sums are differentiated termwise, the square-pullback
factorization is exact, and the lower derivative is evaluated by the Euler
operator `X·d/dX`. -/
theorem jet_identity {d : ℕ} (x y : Fin d → ℝ)
    (_hx : ∀ k, |x k| ≤ 1) (_hy : ∀ l, |y l| ≤ 1)
    (hp E F N : Polynomial ℝ)
    (hfx : polyVec x = hp * E.comp (Polynomial.X ^ 2))
    (hfy : polyVec y = hp * F.comp (Polynomial.X ^ 2))
    (hNval : ∀ s : ℝ,
      N.eval (s ^ 2) = Complex.normSq (evalC (Complex.I * s) hp))
    (s : ℝ) :
    jetCoeff x y s =
      -2 * s ^ 2 * N.eval (s ^ 2)
        * (Polynomial.derivative E * F
          - E * Polynomial.derivative F).eval (-(s ^ 2)) := by
  let n : ℕ := max E.natDegree F.natDegree + 1
  let e : Fin n → ℝ := fun i ↦ E.coeff i
  let f : Fin n → ℝ := fun i ↦ F.coeff i
  have hEdeg : E.natDegree < n := by dsimp [n]; omega
  have hFdeg : F.natDegree < n := by dsimp [n]; omega
  have he : polyVec e = E := by
    exact polyVec_coeff_of_natDegree_lt E hEdeg
  have hf : polyVec f = F := by
    exact polyVec_coeff_of_natDegree_lt F hFdeg
  let A : ℝ → ℝ := fun φ ↦ Complex.normSq
    (evalC (Complex.exp ((φ : ℂ) * Complex.I) * (s : ℂ)) hp)
  let B : ℝ → ℝ := fun φ ↦ sinSum (2 * φ) e f (s ^ 2)
  have hfactor : ∀ φ : ℝ, sinSum φ x y s = A φ * B φ := by
    intro φ
    simpa [A, B] using
      sinSum_sq_factor φ s x y e f hp E F hfx hfy he hf
  have hA : DifferentiableAt ℝ A (Real.pi / 2) := by
    simpa [A] using
      differentiableAt_normSq_evalC_rotating hp s (Real.pi / 2)
  have hinner : HasDerivAt (fun φ : ℝ ↦ 2 * φ) 2 (Real.pi / 2) := by
    exact hasDerivAt_const_mul (x := Real.pi / 2) 2
  have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
  have hout : HasDerivAt (fun θ : ℝ ↦ sinSum θ e f (s ^ 2))
      (jetAt Real.pi e f (s ^ 2)) (2 * (Real.pi / 2)) := by
    simpa only [hpi] using sinSum_hasDerivAt Real.pi e f (s ^ 2)
  have hB : HasDerivAt B (2 * jetAt Real.pi e f (s ^ 2)) (Real.pi / 2) := by
    have hcomp := hout.comp (Real.pi / 2) hinner
    simpa [B, Function.comp_def, mul_comm] using hcomp
  have hB0 : B (Real.pi / 2) = 0 := by
    change sinSum (2 * (Real.pi / 2)) e f (s ^ 2) = 0
    rw [hpi]
    exact sinSum_pi_eq_zero e f (s ^ 2)
  have hA0 : A (Real.pi / 2) = N.eval (s ^ 2) := by
    dsimp [A]
    have hexp : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.I := by
      simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
        Complex.exp_pi_div_two_mul_I
    rw [hexp]
    exact (hNval s).symm
  have hproduct : HasDerivAt (A * B)
      (N.eval (s ^ 2) * (2 * jetAt Real.pi e f (s ^ 2)))
      (Real.pi / 2) := by
    simpa [hA0, hB0] using hA.hasDerivAt.mul hB
  have horiginal : HasDerivAt (fun φ : ℝ ↦ sinSum φ x y s)
      (jetCoeff x y s) (Real.pi / 2) := by
    simpa using sinSum_hasDerivAt (Real.pi / 2) x y s
  have hfun : (fun φ : ℝ ↦ sinSum φ x y s) = A * B := by
    funext φ
    simpa using hfactor φ
  have hproduct' : HasDerivAt (fun φ : ℝ ↦ sinSum φ x y s)
      (N.eval (s ^ 2) * (2 * jetAt Real.pi e f (s ^ 2)))
      (Real.pi / 2) := by
    rw [hfun]
    exact hproduct
  have hderiv : jetCoeff x y s =
      N.eval (s ^ 2) * (2 * jetAt Real.pi e f (s ^ 2)) :=
    horiginal.unique hproduct'
  rw [hderiv, jetAt_pi_eq_wronskian, he, hf]
  ring

end

end PhaseRetrieval