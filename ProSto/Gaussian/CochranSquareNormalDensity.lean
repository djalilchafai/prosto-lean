import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The change-of-variables density for a squared standard normal

Source: `ch-gaussiennes.tex:308–312`, the one-coordinate base case of the
chi-square/Gamma recurrence. The two inverse branches of `x ↦ x²` contribute
equally; after the Jacobian factor `1/(2√x)` each, their sum simplifies to
the Gamma(1/2, rate 1/2) density. This file formalizes that pointwise density
calculation. The measure-level change-of-variables identity remains a
separate step and is not assumed here.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The density obtained from the two square-root branches of the squaring
map, including their one-dimensional Jacobian factors. -/
noncomputable def squareNormalChangeOfVariablesDensity (x : ℝ) : ℝ :=
  if 0 < x then
    gaussianPDFReal 0 1 (Real.sqrt x) / (2 * Real.sqrt x) +
      gaussianPDFReal 0 1 (-Real.sqrt x) / (2 * Real.sqrt x)
  else 0

/-- The positive and negative inverse branches of squaring give the same
standard-normal density. -/
theorem gaussianPDFReal_sqrt_eq_neg_sqrt (x : ℝ) :
    gaussianPDFReal 0 1 (Real.sqrt x) =
      gaussianPDFReal 0 1 (-Real.sqrt x) := by
  simp [gaussianPDFReal_def]

/-- At every positive point, the Jacobian density produced by squaring a
standard normal is exactly the Gamma(1/2, rate 1/2) density. -/
theorem squareNormalChangeOfVariablesDensity_eq_gammaPDFReal
    (x : ℝ) (hx : 0 < x) :
    squareNormalChangeOfVariablesDensity x = gammaPDFReal (1 / 2) (1 / 2) x := by
  rw [squareNormalChangeOfVariablesDensity, ite_eq_left hx]
  rw [gaussianPDFReal_sqrt_eq_neg_sqrt]
  ring_nf
  have hsqrtx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hxpow : x ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt x)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = (-1 : ℝ) / 2 by norm_num,
      Real.rpow_div_two_eq_sqrt (-1) hx.le]
    simp [Real.rpow_neg_one]
  simp only [gaussianPDFReal_def, gammaPDFReal, ite_eq_left hx.le,
    Real.Gamma_one_half_eq, sub_zero, one_mul]
  rw [neg_sq, hsqrtx, hxpow]
  have hconst : (Real.sqrt (2 * Real.pi))⁻¹ =
      Real.sqrt (1 / 2) / Real.sqrt Real.pi := by
    rw [Real.sqrt_div (by norm_num : 0 ≤ (1 : ℝ)) 2,
      Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)) Real.pi]
    simp only [Real.sqrt_one]
    field_simp
  simp only [NNReal.coe_one, mul_one, div_one]
  rw [hconst, ← Real.sqrt_eq_rpow]
  ring_nf

end ProSto.Gaussian
