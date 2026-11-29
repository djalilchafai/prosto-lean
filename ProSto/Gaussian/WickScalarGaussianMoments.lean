import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Scalar even moments used in the source coefficient proof of Wick

Source: `ch-gaussiennes.tex:wick`, preceding scalar moment calculation and
second proof. The recursion is derived from the Gaussian MGF differential
equation using Leibniz; no moment recursion is an input.
-/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Gaussian

private theorem wick_iteratedDeriv_id_mul_zero
    (f : ℝ → ℝ) (n : ℕ) (hf : ContDiff ℝ ⊤ f) :
    iteratedDeriv (n + 1) (fun t => t * f t) 0 =
      (n + 1 : ℝ) * iteratedDeriv n f 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) (hf.of_le (by simp)).contDiffAt]
  simp_rw [iteratedDeriv_fun_id_zero]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

private theorem wick_gaussian_mgf_deriv (v : ℝ≥0) :
    deriv (fun t : ℝ => Real.exp ((v : ℝ) * t ^ 2 / 2)) =
      fun t => (v : ℝ) * (t * Real.exp ((v : ℝ) * t ^ 2 / 2)) := by
  funext t
  rw [_root_.deriv_exp (by fun_prop)]
  simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id,
    Nat.cast_ofNat, DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul,
    deriv_fun_pow, Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
  ring

/-- Scalar moment recursion derived from the actual centered Gaussian law. -/
theorem wick_gaussianReal_moment_succ_two (v : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, x ^ (n + 2) ∂gaussianReal 0 v) =
      (n + 1 : ℝ) * v * (∫ x : ℝ, x ^ n ∂gaussianReal 0 v) := by
  have hm (k : ℕ) : (∫ x : ℝ, x ^ k ∂gaussianReal 0 v) =
      iteratedDeriv k (fun t : ℝ => Real.exp ((v : ℝ) * t ^ 2 / 2)) 0 := by
    change (∫ x : ℝ, (id ^ k) x ∂gaussianReal 0 v) = _
    rw [← iteratedDeriv_mgf_zero (by simp) k, mgf_id_gaussianReal]
    simp
  rw [hm (n + 2), hm n]
  rw [show n + 2 = (n + 1) + 1 by omega, iteratedDeriv_succ', wick_gaussian_mgf_deriv,
    iteratedDeriv_const_mul_field, wick_iteratedDeriv_id_mul_zero _ n (by fun_prop)]
  ring

/-- All scalar even moments, also for variance zero and moment order zero. -/
theorem wick_gaussianReal_even_moment (v : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, x ^ (2 * n) ∂gaussianReal 0 v) =
      (Nat.doubleFactorial (2 * n - 1) : ℝ) * (v : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega,
      wick_gaussianReal_moment_succ_two, ih]
    have hd : Nat.doubleFactorial (2 * n + 1) =
        (2 * n + 1) * Nat.doubleFactorial (2 * n - 1) :=
      Nat.doubleFactorial_add_one (2 * n)
    rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega, hd, Nat.cast_mul, pow_succ]
    push_cast
    ring

end ProSto.Gaussian
