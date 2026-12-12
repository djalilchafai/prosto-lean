import ProSto.Gaussian.CochranGammaConvolutionSupport
import ProSto.Gaussian.CochranGammaConvolutionKernel
import ProSto.Gaussian.CochranBetaKernelIntegrability
import ProSto.Gaussian.CochranENNRealBetaKernelIntegral
import ProSto.Gaussian.CochranGammaBetaNormalization
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Beta evaluation of the Gamma convolution density

Source: `ch-gaussiennes.tex:308–312`.  This module evaluates the fiber integral
by the scaled real Beta integral and identifies the resulting convolution
density with the Gamma density of summed shape.  Positivity of the two shapes,
rate, and fiber endpoint are explicit because the source calculation uses the
Gamma density formula on the positive half-line.
-/

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory

namespace ProSto.Gaussian

private theorem gammaPDF_product_eq_ofReal_kernel
    (a b r x y : ℝ) (ha : 0 < a) (hr : 0 < r)
    (hy : 0 < y) (hyx : y < x) :
    gammaPDF a r y * gammaPDF b r (x - y) =
      ENNReal.ofReal ((r ^ a / Real.Gamma a) * (r ^ b / Real.Gamma b) *
        Real.exp (-(r * x)) * y ^ (a - 1) * (x - y) ^ (b - 1)) := by
  have hy0 : 0 ≤ y := le_of_lt hy
  have hxy0 : 0 ≤ x - y := le_of_lt (by linarith : 0 < x - y)
  simp only [gammaPDF]
  rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hr y)]
  congr 1
  exact gammaPDF_product_on_convolution_fiber a b r x y hy hyx

/-- The real-valued beta integral evaluates the kernel on a positive fiber. -/
theorem gammaFiberKernel_integral_eq
    (a b r x : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hx : 0 < x) :
    ∫ y in Ioc (0 : ℝ) x,
      (r ^ a / Real.Gamma a) * (r ^ b / Real.Gamma b) *
        Real.exp (-(r * x)) * y ^ (a - 1) * (x - y) ^ (b - 1) =
      (r ^ a / Real.Gamma a) * (r ^ b / Real.Gamma b) *
        Real.exp (-(r * x)) * x ^ (a + b - 1) * beta a b := by
  let c : ℝ := (r ^ a / Real.Gamma a) * (r ^ b / Real.Gamma b) *
    Real.exp (-(r * x))
  have hKernel := integrableOn_gammaFiber_rpowKernel a b x ha hb hx
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  calc
    ∫ y in Ioc (0 : ℝ) x,
        (r ^ a / Real.Gamma a) * (r ^ b / Real.Gamma b) *
          Real.exp (-(r * x)) * y ^ (a - 1) * (x - y) ^ (b - 1)
      = ∫ y in Ioc (0 : ℝ) x,
          c * (y ^ (a - 1) * (x - y) ^ (b - 1)) := by
            apply integral_congr_ae
            filter_upwards with y
            dsimp [c]
            ring
    _ = c * ∫ y in Ioc (0 : ℝ) x,
          y ^ (a - 1) * (x - y) ^ (b - 1) := integral_const_mul c _
    _ = c * ∫ y in (0 : ℝ)..x,
          y ^ (a - 1) * (x - y) ^ (b - 1) := by
            rw [← intervalIntegral.integral_of_le hx.le]
    _ = c * (x ^ (a + b - 1) * beta a b) := by
          rw [intervalIntegral_rpow_kernel_eq_scaled_beta a b x ha hb hx]
    _ = _ := by dsimp [c]; ring

/-- Pointwise Gamma density convolution on a positive fiber, evaluated by the
source Beta-integral calculation. -/
theorem gammaPDF_lconvolution_eq_gammaPDF
    (a b r x : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hx : 0 < x) :
    (gammaPDF a r ⋆ₗ[volume] gammaPDF b r) x = gammaPDF (a + b) r x := by
  rw [gammaPDF_lconvolution_eq_setLIntegral]
  have hInterior : (fun y : ℝ => gammaPDF a r y * gammaPDF b r (x - y)) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) x)]
      (fun y => ENNReal.ofReal ((r ^ a / Real.Gamma a) *
        (r ^ b / Real.Gamma b) * Real.exp (-(r * x)) *
          y ^ (a - 1) * (x - y) ^ (b - 1))) := by
    have hxne : ∀ᵐ y ∂volume.restrict (Ioc (0 : ℝ) x), y ≠ x := by
      have hmeas : MeasurableSet {y : ℝ | y ≠ x} := by
        have hEq : {y : ℝ | y ≠ x} = ({x} : Set ℝ)ᶜ := by ext y; simp
        rw [hEq]
        exact measurableSet_singleton x |>.compl
      apply (ae_restrict_iff hmeas).2
      filter_upwards [volume.ae_ne x] with y hy
      intro _
      exact hy
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hxne] with y hyI hxne
    have hyx : y < x := lt_of_le_of_ne hyI.2 hxne
    exact gammaPDF_product_eq_ofReal_kernel a b r x y ha hr hyI.1 hyx
  rw [lintegral_congr_ae hInterior]
  let c : ℝ := (r ^ a / Real.Gamma a) * (r ^ b / Real.Gamma b) *
    Real.exp (-(r * x))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hBridge := ofReal_integral_gammaFiberKernel_eq_lintegral a b x c ha hb hx hc
  calc
    ∫⁻ y in Ioc (0 : ℝ) x,
        ENNReal.ofReal ((r ^ a / Real.Gamma a) * (r ^ b / Real.Gamma b) *
          Real.exp (-(r * x)) * y ^ (a - 1) * (x - y) ^ (b - 1))
      = ∫⁻ y in Ioc (0 : ℝ) x,
          ENNReal.ofReal (c * (y ^ (a - 1) * (x - y) ^ (b - 1))) := by
            apply lintegral_congr_ae
            filter_upwards with y
            congr 1
            dsimp [c]
            ring
    _ = ENNReal.ofReal (∫ y in Ioc (0 : ℝ) x,
          c * (y ^ (a - 1) * (x - y) ^ (b - 1))) := hBridge.symm
    _ = ENNReal.ofReal ((r ^ a / Real.Gamma a) * (r ^ b / Real.Gamma b) *
          Real.exp (-(r * x)) * x ^ (a + b - 1) * beta a b) := by
            apply congrArg ENNReal.ofReal
            simpa [c, mul_assoc] using gammaFiberKernel_integral_eq a b r x ha hb hr hx
    _ = gammaPDF (a + b) r x := by
      have hcoeff := gammaDensityCoefficient_mul_beta a b r ha hb hr
      have hreal :
          (r ^ a / Real.Gamma a) * (r ^ b / Real.Gamma b) *
            Real.exp (-(r * x)) * x ^ (a + b - 1) * beta a b =
          gammaPDFReal (a + b) r x := by
        rw [gammaPDFReal, ite_eq_left hx.le]
        calc
          _ = ((r ^ a / Real.Gamma a) * (r ^ b / Real.Gamma b) * beta a b) *
              (x ^ (a + b - 1) * Real.exp (-(r * x))) := by ring
          _ = _ := by rw [hcoeff]; ring
      rw [hreal, gammaPDF]

/-- The density convolution agrees almost everywhere with the summed-shape
Gamma density. The value at the single fiber `x=0` is intentionally ignored:
the density convolution can differ there when the summed shape is one. -/
theorem gammaPDF_lconvolution_ae_eq_gammaPDF
    (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    (fun x => (gammaPDF a r ⋆ₗ[volume] gammaPDF b r) x) =ᵐ[volume]
      gammaPDF (a + b) r := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx0
  by_cases hx : 0 < x
  · exact gammaPDF_lconvolution_eq_gammaPDF a b r x ha hb hr hx
  · have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hx) hx0
    have hconv : (gammaPDF a r ⋆ₗ[volume] gammaPDF b r) x = 0 := by
      rw [gammaPDF_lconvolution_eq_setLIntegral]
      have hxnonpos : ¬ 0 < x := not_lt_of_ge (le_of_lt hxneg)
      simp [Set.Ioc_eq_empty hxnonpos]
    rw [hconv, gammaPDF_of_neg hxneg]

/-- The measure-level Gamma convolution identity on positive shape parameters,
obtained from the explicit fiber Beta calculation above. -/
theorem gammaMeasure_conv_eq
    (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    gammaMeasure a r ∗ gammaMeasure b r = gammaMeasure (a + b) r := by
  change (volume.withDensity (gammaPDF a r)) ∗
      (volume.withDensity (gammaPDF b r)) =
    volume.withDensity (gammaPDF (a + b) r)
  change (volume.withDensity (ENNReal.ofReal ∘ gammaPDFReal a r)) ∗
      (volume.withDensity (ENNReal.ofReal ∘ gammaPDFReal b r)) =
    volume.withDensity (ENNReal.ofReal ∘ gammaPDFReal (a + b) r)
  rw [MeasureTheory.conv_withDensity_eq_lconvolution
      (ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal a r))
      (ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal b r))]
  exact MeasureTheory.withDensity_congr_ae
    (gammaPDF_lconvolution_ae_eq_gammaPDF a b r ha hb hr)

end ProSto.Gaussian
