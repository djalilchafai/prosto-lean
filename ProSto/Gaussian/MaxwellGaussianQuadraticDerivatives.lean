import ProSto.Gaussian.MaxwellGaussianJetNormIntegrable
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Concrete derivatives of the Maxwell Gaussian exponent

Source: `ch-gaussiennes.tex:thm:maxwell`, lines 427–433. The smoothing density
uses the standard Gaussian kernel. Its exponent has first derivative
`-innerSL ℝ x`, constant second derivative `-innerSL ℝ`, and vanishing
higher derivatives. The exponent is analytic (`⊤`); the integrated kernel
is proved smooth (`∞`) in the companion module. These formulas discharge the previously explicit
quadratic-exponent bounds in the Gaussian jet estimate.
-/

open MeasureTheory

namespace ProSto.Gaussian

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exponent of the standard isotropic Gaussian. -/
def maxwellGaussianExponent (x : E) : ℝ := -‖x‖ ^ 2 / 2

theorem maxwellGaussianExponent_contDiff :
    ContDiff ℝ ⊤ (maxwellGaussianExponent : E → ℝ) := by
  unfold maxwellGaussianExponent
  exact (contDiff_id.norm_sq (𝕜 := ℝ)).neg.div_const 2

theorem maxwellGaussianExponent_fderiv :
    fderiv ℝ (maxwellGaussianExponent : E → ℝ) =
      fun x => -innerSL ℝ x := by
  funext x
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1 / 2 : ℝ))).fderiv
  convert h using 1
  · congr 1; funext y; simp [maxwellGaussianExponent]; ring
  · norm_num [two_smul, smul_add]
    module

theorem maxwellGaussianExponent_second_fderiv :
    fderiv ℝ (fderiv ℝ (maxwellGaussianExponent : E → ℝ)) =
      fun _ => -(innerSL ℝ (E := E)) := by
  rw [maxwellGaussianExponent_fderiv]
  funext x
  exact ((innerSL ℝ (E := E)).hasFDerivAt.neg).fderiv

/-- All positive-order exponent derivatives satisfy the Gaussian composition
estimate: order one is linear, order two is bounded by one, later orders vanish. -/
theorem maxwellGaussianExponent_iteratedFDeriv_bound (x : E) (i : ℕ) (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (maxwellGaussianExponent : E → ℝ) x‖ ≤ (1 + ‖x‖) ^ i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  cases j with
  | zero =>
      simp only [Nat.add_zero, pow_one, norm_iteratedFDeriv_one,
        maxwellGaussianExponent_fderiv, norm_neg, innerSL_apply_norm]
      linarith
  | succ j =>
      rw [show 1 + (j + 1) = (j + 1) + 1 by omega,
        ← norm_iteratedFDeriv_fderiv,
        ← norm_iteratedFDeriv_fderiv, maxwellGaussianExponent_second_fderiv]
      cases j with
      | zero =>
          rw [norm_iteratedFDeriv_zero, norm_neg]
          exact (norm_innerSL_le (𝕜 := ℝ) (E := E)).trans (one_le_pow₀ (by linarith [norm_nonneg x]))
      | succ j =>
          rw [iteratedFDeriv_succ_const]
          simp only [Pi.zero_apply, norm_zero]
          positivity

/-- Concrete polynomial Gaussian envelope for every iterated Gaussian jet. -/
theorem maxwellGaussian_exp_iteratedFDeriv_bound (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (Real.exp ∘ (maxwellGaussianExponent : E → ℝ)) x‖ ≤
      (n.factorial : ℝ) * Real.exp (-‖x‖ ^ 2 / 2) * (1 + ‖x‖) ^ n := by
  exact maxwell_exp_quadratic_iteratedFDeriv_bound _
    maxwellGaussianExponent_contDiff n x
    (fun i hi _ => maxwellGaussianExponent_iteratedFDeriv_bound x i hi)

/-- Each Gaussian jet has a global constant bound, independently of the point. -/
theorem maxwellGaussian_exp_iteratedFDeriv_globally_bounded (n : ℕ) :
    ∃ C : ℝ, ∀ x : E,
      ‖iteratedFDeriv ℝ n (Real.exp ∘ (maxwellGaussianExponent : E → ℝ)) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := maxwell_one_add_polynomial_gaussian_bounded n
  refine ⟨(n.factorial : ℝ) * C, fun x => ?_⟩
  calc
    _ ≤ (n.factorial : ℝ) * Real.exp (-‖x‖ ^ 2 / 2) * (1 + ‖x‖) ^ n :=
      maxwellGaussian_exp_iteratedFDeriv_bound n x
    _ = (n.factorial : ℝ) * ((1 + ‖x‖) ^ n * Real.exp (-‖x‖ ^ 2 / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC ‖x‖ (norm_nonneg _)) (by positivity)

/-- Every shifted Gaussian jet norm is integrable against every finite measure;
no moments of the shift and no assumed exponent derivative bounds are needed. -/
theorem maxwellGaussian_exp_shifted_jet_norm_integrable
    {α : Type*} [MeasurableSpace α] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure α} [IsFiniteMeasure μ]
    (h : α → E) (hh : Measurable h) (x : E) (n : ℕ) :
    Integrable (fun a =>
      ‖iteratedFDeriv ℝ n (Real.exp ∘ (maxwellGaussianExponent : E → ℝ)) (x - h a)‖) μ := by
  exact maxwell_shifted_exp_quadratic_jet_norm_integrable h hh x _
    maxwellGaussianExponent_contDiff n (fun _ => rfl)
    (fun z i hi _ => maxwellGaussianExponent_iteratedFDeriv_bound z i hi)

end
end ProSto.Gaussian
