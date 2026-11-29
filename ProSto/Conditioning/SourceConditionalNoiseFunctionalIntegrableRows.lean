import ProSto.Conditioning.SourceConditionalNoiseFunctionalPositive
import ProSto.Conditioning.SourceConditionalIntegrablePositiveVersions

/-! Finite original means imply almost-everywhere finite parameter means,
using the positive functional-class theorem rather than a joint-law contract. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceNoiseFunctional_ofReal_toReal
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (u : Ω → ℝ)
    (hu : Measurable[mΩ] u) (hi : Integrable u P) (hp : 0 ≤ᵐ[P] u) :
    letI : MeasurableSpace Ω := mΩ
    (fun ω => (sourcePositiveConditionalCandidate P B hB (fun ω => ENNReal.ofReal (u ω))
      (ENNReal.measurable_ofReal.comp hu) ω).toReal) =ᵐ[P]
      sourceSignedConditionalCandidate P B hB u hi := by
  letI : MeasurableSpace Ω := mΩ
  have hc := sourcePositiveCandidate_congr_ae P B hB
    (fun ω => ENNReal.ofReal (u ω)) (sourceIntegrableOfReal P u hi)
    (ENNReal.measurable_ofReal.comp hu) (sourceIntegrableOfReal_measurable P u hi)
    (sourceIntegrableOfReal_ae_eq P u hi).symm
  filter_upwards [hc, sourcePositiveOfIntegrable_toReal_ae_eq_signed P B hB u hi hp] with ω hc hs
  exact (congrArg ENNReal.toReal hc).trans hs

theorem sourceNoiseFunctional_positive_row_finite
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ) (hf : Measurable f) (hp : ∀ p, 0 ≤ f p)
    (hi : Integrable (fun ω => f (X ω,Y ω)) P) :
    letI : MeasurableSpace Ω := mΩ
    (∀ᵐ ω ∂P, sourceConditionalNoisePositiveAverage P X (fun p => ENNReal.ofReal (f p)) (Y ω) < ∞) ∧
    ((fun ω => (sourceConditionalNoisePositiveAverage P X (fun p => ENNReal.ofReal (f p)) (Y ω)).toReal) =ᵐ[P]
      sourceSignedConditionalCandidate P B hB (fun ω => f (X ω,Y ω)) hi) := by
  letI : MeasurableSpace Ω := mΩ
  have hu := hf.comp (hX.prodMk (hY.mono hB le_rfl))
  have he := sourceNoiseFunctional_positive_source P B hB X Y hX hY hIndep
    (fun p => ENNReal.ofReal (f p)) (ENNReal.measurable_ofReal.comp hf)
  have hfin : (∫⁻ ω, ENNReal.ofReal (f (X ω,Y ω)) ∂P) < ∞ := by
    rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω => hp _)]
    exact ENNReal.ofReal_lt_top
  have hc := sourcePositiveCandidate_finite_mean P B hB _
    (ENNReal.measurable_ofReal.comp hu) hfin
  refine ⟨?_, ?_⟩
  · filter_upwards [he,hc.1] with ω he hf
    rwa [←he]
  · exact (Filter.EventuallyEq.symm (he.mono fun _ h => congrArg ENNReal.toReal h)).trans
      (sourceNoiseFunctional_ofReal_toReal P B hB _ hu hi (Eventually.of_forall fun ω => hp _))

theorem sourceNoiseFunctional_nonnegative_row_integrable
    {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) (X : Ω → E) (hX : Measurable X)
    (f : E × F → ℝ) (hf : Measurable f) (hp : ∀ p, 0 ≤ f p) (y : F)
    (hfin : sourceConditionalNoisePositiveAverage P X (fun p => ENNReal.ofReal (f p)) y < ∞) :
    Integrable (fun ω => f (X ω,y)) P := by
  exact (lintegral_ofReal_ne_top_iff_integrable
    ((hf.comp (hX.prodMk measurable_const)).aestronglyMeasurable)
    (Eventually.of_forall fun ω => hp _)).mp hfin.ne

theorem sourceNoiseFunctional_nonnegative_row_integral
    {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) (X : Ω → E) (hX : Measurable X)
    (f : E × F → ℝ) (hf : Measurable f) (hp : ∀ p, 0 ≤ f p) (y : F)
    (hfin : sourceConditionalNoisePositiveAverage P X (fun p => ENNReal.ofReal (f p)) y < ∞) :
    sourceConditionalNoiseSignedAverage P X f y =
      (sourceConditionalNoisePositiveAverage P X (fun p => ENNReal.ofReal (f p)) y).toReal := by
  have hi := sourceNoiseFunctional_nonnegative_row_integrable P X hX f hf hp y hfin
  have h := congrArg ENNReal.toReal
    (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω => hp _))
  simpa only [sourceConditionalNoiseSignedAverage, sourceConditionalNoisePositiveAverage,
    ENNReal.toReal_ofReal (integral_nonneg (fun ω => hp _))] using h

end ProSto.Conditioning
