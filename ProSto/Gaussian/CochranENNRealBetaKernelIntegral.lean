import ProSto.Gaussian.CochranBetaKernelIntegrability

/-!
# Bochner-to-ENNReal bridge for the beta kernel

Source: `ch-gaussiennes.tex:308–312`.  Given the integrability established
from the beta convergence theorem, Mathlib's nonnegative integral identity
converts the real fiber integral to the ENNReal lintegral used by density
convolution.
-/

open MeasureTheory ProbabilityTheory Set

namespace ProSto.Gaussian

theorem ofReal_integral_gammaFiberKernel_eq_lintegral
    (a b x c : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hc : 0 ≤ c) :
    ENNReal.ofReal (∫ y in Ioc (0 : ℝ) x,
        c * (y ^ (a - 1) * (x - y) ^ (b - 1))) =
      ∫⁻ y in Ioc (0 : ℝ) x,
        ENNReal.ofReal (c * (y ^ (a - 1) * (x - y) ^ (b - 1))) := by
  let f : ℝ → ℝ := fun y => c * (y ^ (a - 1) * (x - y) ^ (b - 1))
  have hIntKernel := integrableOn_gammaFiber_rpowKernel a b x ha hb hx
  have hInt : Integrable f (volume.restrict (Ioc 0 x)) := by
    simpa [f] using hIntKernel.const_mul c
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 x)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 ≤ y := hy.1.le
    have hyx : 0 ≤ x - y := by linarith [hy.2]
    simp only [f]
    exact mul_nonneg hc (mul_nonneg (Real.rpow_nonneg hy0 _) (Real.rpow_nonneg hyx _))
  change ENNReal.ofReal (∫ y, f y ∂volume.restrict (Ioc 0 x)) =
    ∫⁻ y, ENNReal.ofReal (f y) ∂volume.restrict (Ioc 0 x)
  exact ofReal_integral_eq_lintegral_ofReal hInt hNonneg

end ProSto.Gaussian
