import ProSto.Conditioning.SourceConditionalNoisePositive
import ProSto.Conditioning.SourceConditionalNoiseSigned

/-! Independent-noise averaging567–576,588–602: original-space formulas
and printed joint-law/Fubini route, on arbitrary measurable state spaces.
The alternate archived functional-monotone-class proof583–587 is separate. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceConditionalNoise_full_source
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ) (hf : Measurable f) (hi : Integrable (fun ω => f (X ω,Y ω)) P) :
    letI : MeasurableSpace Ω := mΩ
    Measurable[B] (fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)) ∧
      Integrable (fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)) P ∧
      (∀ᵐ ω ∂P, Integrable (fun v => f (X v,Y ω)) P) ∧
      sourceSignedConditionalCandidate P B hB (fun ω => f (X ω,Y ω)) hi =ᵐ[P]
        fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω) := by
  letI : MeasurableSpace Ω := mΩ
  exact ⟨(sourceConditionalNoiseSignedAverage_measurable P X hX f hf).comp hY,
    sourceConditionalNoise_signed_average_integrable P B hB X Y hX hY hIndep f hf hi,
    sourceConditionalNoise_signed_sections_integrable P B hB X Y hX hY hIndep f hf hi,
    sourceConditionalNoise_signed_source P B hB X Y hX hY hIndep f hf hi⟩

 theorem sourceConditionalNoise_nonnegative_real_source
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ) (hf : Measurable f) (_hpos : ∀ p, 0 ≤ f p) :
    letI : MeasurableSpace Ω := mΩ
    sourcePositiveConditionalCandidate P B hB (fun ω => ENNReal.ofReal (f (X ω,Y ω)))
      (hf.ennreal_ofReal.comp (hX.prodMk (hY.mono hB le_rfl))) =ᵐ[P]
      fun ω => sourceConditionalNoisePositiveAverage P X (fun p => ENNReal.ofReal (f p)) (Y ω) := by
  letI : MeasurableSpace Ω := mΩ
  exact sourceConditionalNoise_positive_source P B hB X Y hX hY hIndep _ hf.ennreal_ofReal

 theorem sourceConditionalNoise_signed_average_ignore_left
    {Ω E F : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (ψ : F → ℝ) (y : F) :
    sourceConditionalNoiseSignedAverage P X (fun p => ψ p.2) y=ψ y := by
  simp [sourceConditionalNoiseSignedAverage]

 theorem sourceConditionalNoise_positive_average_ignore_left
    {Ω E F : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (ψ : F → ℝ≥0∞) (y : F) :
    sourceConditionalNoisePositiveAverage P X (fun p => ψ p.2) y=ψ y := by
  simp [sourceConditionalNoisePositiveAverage]

 theorem sourceConditionalNoise_signed_average_ignore_right
    {Ω E F : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → E) (φ : E → ℝ) (y : F) :
    sourceConditionalNoiseSignedAverage P X (fun p => φ p.1) y=(∫ ω, φ (X ω) ∂P) := rfl

 theorem sourceConditionalNoise_positive_average_ignore_right
    {Ω E F : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → E) (φ : E → ℝ≥0∞) (y : F) :
    sourceConditionalNoisePositiveAverage P X (fun p => φ p.1) y=(∫⁻ ω, φ (X ω) ∂P) := rfl

end ProSto.Conditioning
