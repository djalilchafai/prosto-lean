import ProSto.Conditioning.SourceConditionalNoiseFunctionalSigned

/-! Archived ch-conditionnement583–587, alternate functional-monotone-class
proof of the actual independent-noise averaging statement567–576. The
functional class is proved linear and closed under bounded monotone limits;
the separable generating family is multiplicatively stable. Unbounded
positive inputs follow by actual truncation MCT, and signed L1 inputs by
actual positive/negative parts. The ambiguous archived577 wording is separate. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConditionalNoise_functional_full_source
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ) (hf : Measurable f)
    (hi : Integrable (fun ω => f (X ω,Y ω)) P) :
    letI : MeasurableSpace Ω := mΩ
    Measurable[B] (fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)) ∧
    Integrable (fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)) P ∧
    (∀ᵐ ω ∂P, Integrable (fun a => f (X a,Y ω)) P) ∧
    (sourceSignedConditionalCandidate P B hB (fun ω => f (X ω,Y ω)) hi =ᵐ[P]
      fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)) := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨hr,hi',he⟩ := sourceNoiseFunctional_signed_source P B hB X Y hX hY hIndep f hf hi
  exact ⟨(sourceConditionalNoiseSignedAverage_measurable P X hX f hf).comp hY,hi',hr,he⟩

theorem sourceConditionalNoise_functional_nonnegative_real_source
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
  exact sourceNoiseFunctional_positive_source P B hB X Y hX hY hIndep _ hf.ennreal_ofReal

end ProSto.Conditioning
