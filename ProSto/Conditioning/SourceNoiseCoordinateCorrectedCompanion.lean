import ProSto.Conditioning.SourceConditionalNoiseAESourceTheorem

/-! Labelled second-coordinate-independent companions for the undefined
coordinate in ch-conditionnement.tex577–579. These are actual original-P
AE-class statements, not a silent interpretation or edit of that comment. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceNoiseCoordinate_ignore_second_signed_original
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : AEMeasurable[mΩ] X P)
    (hY : SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (φ : E → ℝ) (hφ : Measurable φ) (hi : Integrable (fun ω => φ (X ω)) P) :
    letI : MeasurableSpace Ω := mΩ
    sourceSignedConditionalCandidate P B hB (fun ω => φ (X ω)) hi =ᵐ[P]
      fun _ => ∫ ω, φ (X ω) ∂P := by
  letI : MeasurableSpace Ω := mΩ
  have h := sourceConditionalNoise_original_ae_signed_source P B hB X Y hX hY hIndep
    (fun p => φ p.1) (hφ.comp measurable_fst) hi
  simpa only [sourceConditionalNoise_signed_average_ignore_right] using h.2.2.2

theorem sourceNoiseCoordinate_ignore_second_positive_original
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : AEMeasurable[mΩ] X P)
    (hY : SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (φ : E → ℝ≥0∞) (hφ : Measurable φ) :
    letI : MeasurableSpace Ω := mΩ
    sourcePositiveConditionalAECandidate P B hB (fun ω => φ (X ω))
      (hφ.comp_aemeasurable hX) =ᵐ[P] fun _ => ∫⁻ ω, φ (X ω) ∂P := by
  letI : MeasurableSpace Ω := mΩ
  have h := sourceConditionalNoise_original_ae_positive_source P B hB X Y hX hY hIndep
    (fun p => φ p.1) (hφ.comp measurable_fst)
  simpa only [sourceConditionalNoise_positive_average_ignore_right] using h.2

end ProSto.Conditioning
