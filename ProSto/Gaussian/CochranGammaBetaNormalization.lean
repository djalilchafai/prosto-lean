import ProSto.Gaussian.CochranGammaConvolutionKernel
import Mathlib.Probability.Distributions.Beta

/-!
# Normalization of the Gamma convolution kernel

Source: `ch-gaussiennes.tex:308–312`.  This is the coefficient calculation
after integrating the fiber kernel and applying the beta integral.  The
integral-to-beta bridge and the resulting measure convolution are separate
steps; neither is assumed here.
-/

open ProbabilityTheory

namespace ProSto.Gaussian

/-- The beta normalization turns the product of the two Gamma density
coefficients into the coefficient for shape `a+b`. -/
theorem gammaDensityCoefficient_mul_beta
    (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    (r ^ a / Real.Gamma a) * (r ^ b / Real.Gamma b) * beta a b =
      r ^ (a + b) / Real.Gamma (a + b) := by
  rw [beta]
  rw [Real.rpow_add hr]
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hGab : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp

end ProSto.Gaussian
