import ProSto.Gaussian.GaussianExerciseMomentsScalar

/-! The factorial quotient and odd-factor product of the standard normal
even moment in `ch-gaussiennes.tex`, lines 544–551. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

private theorem odd_double_factorial_product (n : ℕ) :
    Nat.doubleFactorial (2 * n - 1) = ∏ k ∈ Finset.range n, (2 * k + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      Nat.doubleFactorial_add_one, mul_comm]

private theorem odd_double_factorial_quotient (n : ℕ) :
    ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * n.factorial) =
      (Nat.doubleFactorial (2 * n - 1) : ℝ) := by
  apply (div_eq_iff (by positivity)).mpr
  cases n with
  | zero => norm_num [Nat.doubleFactorial]
  | succ k =>
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * (k + 1) - 1)
    rw [show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega,
      Nat.doubleFactorial_two_mul,
      mul_comm (2 ^ (k + 1) * (k + 1).factorial)] at h
    exact_mod_cast h

/-- All three arithmetic forms of the even moment on the original probability
space. For n = 0 the product is empty and all values are one. -/
theorem standard_normal_even_moment_factorials
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) (n : ℕ) :
    let M := ∫ ω, (Z ω) ^ (2 * n) ∂P
    M = ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * n.factorial) ∧
      M = (Nat.doubleFactorial (2 * n - 1) : ℝ) ∧
      M = ∏ k ∈ Finset.range n, ((2 : ℝ) * k + 1) := by
  have hmap := hZ.integral_comp (f := fun x : ℝ => x ^ (2 * n)) (by fun_prop)
  have h := wick_gaussianReal_even_moment 1 n
  simp only [NNReal.coe_one, one_pow, mul_one] at h
  dsimp only [Function.comp_apply] at hmap
  dsimp only
  rw [hmap, h, odd_double_factorial_quotient, odd_double_factorial_product]
  push_cast
  exact ⟨rfl, rfl, rfl⟩

end ProSto.Gaussian
