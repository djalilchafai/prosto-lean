import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Iterated jet bound for an exponential of a quadratic exponent

Source: `ch-gaussiennes.tex:431–433`. This isolates the composition estimate
that turns derivative bounds for the quadratic exponent into a polynomial
times the same Gaussian. The remaining Gaussian-specific obligation is to
prove the displayed derivative bound for `q(x) = -‖x‖²/2`.
-/

open Real

namespace ProSto.Gaussian

/-- If the derivatives of a smooth exponent `q` grow at most like powers of
`1 + ‖x‖`, then the iterated derivatives of `exp ∘ q` have a polynomial
Gaussian envelope. This is an application of Mathlib's explicit composition
bound, with the outer exponential derivatives evaluated exactly. -/
theorem maxwell_exp_quadratic_iteratedFDeriv_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : E → ℝ) (hq : ContDiff ℝ ⊤ q) (n : ℕ) (x : E)
    (hqBound : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i q x‖ ≤ (1 + ‖x‖) ^ i) :
    ‖iteratedFDeriv ℝ n (Real.exp ∘ q) x‖ ≤
      (n.factorial : ℝ) * Real.exp (q x) * (1 + ‖x‖) ^ n := by
  have hExp : ∀ i, i ≤ n →
      ‖iteratedFDeriv ℝ i Real.exp (q x)‖ ≤ Real.exp (q x) := by
    intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hformula := congrFun (iteratedDeriv_exp_const_mul i 1) (q x)
    have habs : |iteratedDeriv i Real.exp (q x)| = Real.exp (q x) := by
      simpa using congrArg abs hformula
    simp [Real.norm_eq_abs, habs]
  have h := norm_iteratedFDeriv_comp_le
    (g := Real.exp) (f := q) (n := n) (N := ⊤)
    contDiff_exp hq (by simp) x hExp hqBound
  simpa using h

end ProSto.Gaussian
