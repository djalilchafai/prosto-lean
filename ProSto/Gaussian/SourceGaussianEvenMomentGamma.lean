import ProSto.Gaussian.GaussianExerciseMomentsScalar
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The half-integer Gamma evaluation of the standard normal even moments,
including the two Lebesgue integrals in `ch-gaussiennes.tex`, lines 547–550. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

private theorem stdNormal_even_moment_gamma (n : ℕ) :
    (∫ x : ℝ, x ^ (2 * n) ∂gaussianReal 0 1) =
      (2 : ℝ) ^ ((n : ℝ) + 1 / 2) / Real.sqrt (2 * Real.pi) *
        Real.Gamma ((n : ℝ) + 1 / 2) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Nat.mul_zero, pow_zero, integral_const,
      smul_eq_mul, Real.Gamma_one_half_eq,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, wick_gaussianReal_moment_succ_two, ih]
    push_cast
    rw [show (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one (by positivity), Real.rpow_add (by norm_num : (0 : ℝ) < 2) ((n : ℝ) + 1 / 2) 1,
      Real.rpow_one]
    ring

/-- For a standard normal random variable on any probability space, its
even moment equals the full-line density integral, the half-line Gamma
integral, and the half-integer Gamma expression printed in the notes. -/
theorem standard_normal_even_moment_gamma_integrals
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) (n : ℕ) :
    let M := ∫ ω, (Z ω) ^ (2 * n) ∂P
    let c := (2 : ℝ) ^ ((n : ℝ) + 1 / 2) / Real.sqrt (2 * Real.pi)
    M = 1 / Real.sqrt (2 * Real.pi) *
        (∫ x : ℝ, x ^ (2 * n) * Real.exp (-x ^ 2 / 2)) ∧
      M = c * (∫ y : ℝ in Set.Ioi 0, y ^ ((n : ℝ) - 1 / 2) * Real.exp (-y)) ∧
      M = c * Real.Gamma ((n : ℝ) + 1 / 2) := by
  have hmap := hZ.integral_comp (f := fun x : ℝ => x ^ (2 * n)) (by fun_prop)
  dsimp only [Function.comp_apply] at hmap
  dsimp only
  rw [hmap]
  have h := stdNormal_even_moment_gamma n
  refine ⟨?_, ?_, h⟩
  · rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp [gaussianPDFReal, mul_assoc, mul_comm, mul_left_comm]
  · rw [h, Real.Gamma_eq_integral (by positivity : 0 < (n : ℝ) + 1 / 2)]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [show (n : ℝ) + 1 / 2 - 1 = n - 1 / 2 by ring, mul_comm]

end ProSto.Gaussian
