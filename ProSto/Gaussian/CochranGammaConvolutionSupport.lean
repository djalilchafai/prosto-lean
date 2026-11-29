import ProSto.Gaussian.CochranENNRealBetaKernelIntegral
import Mathlib.Analysis.LConvolution

/-!
# Support reduction for the Gamma density convolution

The integrand in the additive convolution of two Gamma densities is supported
on the fiber interval `0<y<x`, up to the two endpoint singletons. This module
reduces the whole-line lintegral to that interval; it does not yet evaluate
the integral or claim the Gamma convolution identity.
-/

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory

namespace ProSto.Gaussian

theorem gammaPDF_lconvolution_eq_setLIntegral
    (a b r x : ℝ) :
    (gammaPDF a r ⋆ₗ[volume] gammaPDF b r) x =
      ∫⁻ y in Ioc (0 : ℝ) x, gammaPDF a r y * gammaPDF b r (x - y) := by
  rw [lconvolution_def]
  have hSupport : (fun y : ℝ => gammaPDF a r y * gammaPDF b r (-y + x)) =ᵐ[volume]
      (Ioc (0 : ℝ) x).indicator
        (fun y => gammaPDF a r y * gammaPDF b r (-y + x)) := by
    filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne x] with y hy0 hyx
    by_cases hy : y ∈ Ioc (0 : ℝ) x
    · simp [hy]
    · have hnot : ¬ (0 < y ∧ y ≤ x) := by simpa [mem_Ioc] using hy
      by_cases hneg : y < 0
      · simp [Set.indicator, hy, gammaPDF_of_neg hneg]
      · have hyNonneg : 0 ≤ y := le_of_not_gt hneg
        have hyPos : 0 < y := lt_of_le_of_ne hyNonneg (Ne.symm hy0)
        have hxlt : x < y := by
          by_contra h
          exact hnot ⟨hyPos, le_of_not_gt h⟩
        have harg : -y + x < 0 := by linarith
        simp [Set.indicator, hy, gammaPDF_of_neg harg]
  rw [lintegral_congr_ae hSupport, lintegral_indicator measurableSet_Ioc]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro y hy
  change gammaPDF a r y * gammaPDF b r (-y + x) =
    gammaPDF a r y * gammaPDF b r (x - y)
  congr 1
  abel_nf

end ProSto.Gaussian
