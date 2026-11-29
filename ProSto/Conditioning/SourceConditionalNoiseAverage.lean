import ProSto.Conditioning.SourceConditionalNoiseJointLaw
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual parameter averages in source574–575. Measurability is derived
on arbitrary measurable state spaces; no per-parameter integrability
premise is added to the signed Bochner integral. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def sourceConditionalNoisePositiveAverage {Ω E F : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → E) (f : E × F → ℝ≥0∞) (y : F) : ℝ≥0∞ :=
  ∫⁻ ω, f (X ω,y) ∂P

def sourceConditionalNoiseSignedAverage {Ω E F : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → E) (f : E × F → ℝ) (y : F) : ℝ :=
  ∫ ω, f (X ω,y) ∂P

 theorem sourceConditionalNoisePositiveAverage_measurable
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (hX : Measurable X)
    (f : E × F → ℝ≥0∞) (hf : Measurable f) :
    Measurable (sourceConditionalNoisePositiveAverage P X f) := by
  exact (hf.comp (hX.prodMap measurable_id)).lintegral_prod_left'

 theorem sourceConditionalNoiseSignedAverage_measurable
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (hX : Measurable X)
    (f : E × F → ℝ) (hf : Measurable f) :
    Measurable (sourceConditionalNoiseSignedAverage P X f) := by
  exact (hf.comp (hX.prodMap measurable_id)).stronglyMeasurable.integral_prod_left'.measurable

 theorem sourceConditionalNoisePositiveAverage_map
    {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) (X : Ω → E) (hX : Measurable X)
    (f : E × F → ℝ≥0∞) (hf : Measurable f) (y : F) :
    sourceConditionalNoisePositiveAverage P X f y = ∫⁻ x, f (x,y) ∂P.map X := by
  exact (lintegral_map (hf.comp (measurable_id.prodMk measurable_const)) hX).symm

 theorem sourceConditionalNoiseSignedAverage_map
    {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) (X : Ω → E) (hX : Measurable X)
    (f : E × F → ℝ) (hf : Measurable f) (y : F) :
    sourceConditionalNoiseSignedAverage P X f y = ∫ x, f (x,y) ∂P.map X := by
  exact (integral_map hX.aemeasurable
    (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).symm

end ProSto.Conditioning
