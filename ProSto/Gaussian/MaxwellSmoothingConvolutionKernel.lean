import ProSto.Gaussian.MaxwellSmoothingConvolutionDensity
import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Convolution

/-!
# Kernel formula for Gaussian smoothing

Source: `ch-gaussiennes.tex:435–440`. For an arbitrary finite input measure
and an absolutely continuous noise law, the density of their convolution is
the integral of translated noise densities. The proof is the product-measure
shear `(x,y) ↦ (x,x+y)` followed by Tonelli. This isolates the explicit
convolution kernel; regularity and rotational/product invariance are later
steps.
-/

open MeasureTheory
open scoped MeasureTheory ENNReal

namespace ProSto.Gaussian

/-- If the second factor has density `g` with respect to Lebesgue measure,
then convolution with a finite measure `μ` has density
`x ↦ ∫ g (x-y) dμ(y)`. -/
theorem finiteMeasure_conv_withDensity_eq_kernel
    {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] [SecondCountableTopology E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [MeasurableAdd₂ E] [Measure.IsAddLeftInvariant (volume : Measure E)]
    [SFinite (volume : Measure E)]
    (μ : Measure E) [IsFiniteMeasure μ]
    (g : E → ℝ≥0∞) (hg : Measurable g) :
    Measure.conv μ (volume.withDensity g) =
      volume.withDensity (fun z => ∫⁻ y, g (z - y) ∂μ) := by
  classical
  let k : E → ℝ≥0∞ := fun z => ∫⁻ y, g (z - y) ∂μ
  have hk : Measurable k := by
    dsimp [k]
    fun_prop
  have hShear := measurePreserving_prod_add μ (volume : Measure E)
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hMeas : Measurable (fun p : E × E => φ p.2 * g (p.2 - p.1)) := by
    exact (hφ.comp measurable_snd).mul
      (hg.comp (measurable_snd.sub measurable_fst))
  have hAEMeas : AEMeasurable
      (Function.uncurry fun x y : E => φ y * g (y - x))
      (μ.prod volume) := by
    change AEMeasurable (fun p : E × E => φ p.2 * g (p.2 - p.1)) _
    exact hMeas.aemeasurable
  calc
    ∫⁻ z, φ z ∂Measure.conv μ (volume.withDensity g) =
        ∫⁻ p : E × E, φ (p.1 + p.2) ∂μ.prod (volume.withDensity g) := by
          rw [Measure.conv, lintegral_map hφ measurable_add]
    _ = ∫⁻ p : E × E, (g p.2) * φ (p.1 + p.2) ∂μ.prod volume := by
          rw [prod_withDensity_right hg]
          exact lintegral_withDensity_eq_lintegral_mul₀
            ((hg.comp measurable_snd).aemeasurable)
            ((hφ.comp (measurable_fst.add measurable_snd)).aemeasurable)
    _ = ∫⁻ p : E × E, φ (p.1 + p.2) * g p.2 ∂μ.prod volume := by
          apply lintegral_congr
          intro p
          exact mul_comm _ _
    _ = ∫⁻ p : E × E, φ p.2 * g (p.2 - p.1) ∂μ.prod volume := by
          rw [← hShear.lintegral_comp hMeas]
          apply lintegral_congr_ae
          filter_upwards with p
          simp [sub_eq_add_neg, add_assoc]
    _ = ∫⁻ z, φ z * k z ∂volume := by
          rw [lintegral_prod _ hMeas.aemeasurable,
            lintegral_lintegral_swap hAEMeas]
          apply lintegral_congr
          intro z
          rw [lintegral_const_mul (φ z) (by fun_prop)]
    _ = ∫⁻ z, φ z ∂volume.withDensity k := by
          rw [lintegral_withDensity_eq_lintegral_mul₀ hk.aemeasurable hφ.aemeasurable]
          apply lintegral_congr
          intro z
          change φ z * k z = k z * φ z
          exact mul_comm _ _

end ProSto.Gaussian
