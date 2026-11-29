import ProSto.Gaussian.CochranSquareNormalFullLaw
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Analysis.LConvolution

/-!
# The Gamma convolution kernel in the chi-square recurrence

Source: `ch-gaussiennes.tex:308–312`.  This module isolates the pointwise
calculation inside the density-convolution integral.  It does not assert the
Gamma convolution identity: integrating this kernel still requires the beta
integral calculation.
-/

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace ProSto.Gaussian

/-- On the interior of the convolution fiber `y + z = x`, the product of the
two Gamma densities has the common exponential factor `exp (-r*x)`.  This is
the kernel reduction used before the beta integral in the source recurrence. -/
theorem gammaPDF_product_on_convolution_fiber
    (a b r x y : ℝ) (hy : 0 < y) (hyx : y < x) :
    gammaPDFReal a r y * gammaPDFReal b r (x - y) =
      (r ^ a / Real.Gamma a) * (r ^ b / Real.Gamma b) *
        Real.exp (-(r * x)) * y ^ (a - 1) * (x - y) ^ (b - 1) := by
  have hy0 : 0 ≤ y := le_of_lt hy
  have hzy : 0 < x - y := by linarith
  have hz0 : 0 ≤ x - y := le_of_lt hzy
  simp only [gammaPDFReal, ite_eq_left hy0, ite_eq_left hz0]
  have hexp : Real.exp (-(r * y)) * Real.exp (-(r * (x - y))) = Real.exp (-(r * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (r ^ a / Real.Gamma a * y ^ (a - 1) * Real.exp (-(r * y))) *
        (r ^ b / Real.Gamma b * (x - y) ^ (b - 1) * Real.exp (-(r * (x - y))))
      = (r ^ a / Real.Gamma a) * (r ^ b / Real.Gamma b) *
          Real.exp (-(r * y)) * Real.exp (-(r * (x - y))) *
          y ^ (a - 1) * (x - y) ^ (b - 1) := by ring
    _ = (r ^ a / Real.Gamma a) * (r ^ b / Real.Gamma b) *
          Real.exp (-(r * x)) * y ^ (a - 1) * (x - y) ^ (b - 1) := by
      calc
        _ = (r ^ a / Real.Gamma a) * (r ^ b / Real.Gamma b) *
              (Real.exp (-(r * y)) * Real.exp (-(r * (x - y)))) *
              y ^ (a - 1) * (x - y) ^ (b - 1) := by ring
        _ = _ := by rw [hexp]

end ProSto.Gaussian
