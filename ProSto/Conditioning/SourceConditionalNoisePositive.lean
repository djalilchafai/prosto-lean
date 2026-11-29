import ProSto.Conditioning.SourceConditionalNoisePositiveTests
import ProSto.Conditioning.SourceConditionalUniqueness
import ProSto.Conditioning.SourceSignedConditionalConstruction

/-! Positive independent-noise formula567–595, with its actual Tonelli
multiplier tests and actual source conditional candidate. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceConditionalNoise_positive_source
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ≥0∞) (hf : Measurable f) :
    letI : MeasurableSpace Ω := mΩ
    sourcePositiveConditionalCandidate P B hB (fun ω => f (X ω,Y ω))
      (hf.comp (hX.prodMk (hY.mono hB le_rfl))) =ᵐ[P]
      fun ω => sourceConditionalNoisePositiveAverage P X f (Y ω) := by
  letI : MeasurableSpace Ω := mΩ
  have hm : Measurable (fun ω => f (X ω,Y ω)) := hf.comp (hX.prodMk (hY.mono hB le_rfl))
  have hg : Measurable[B] (fun ω => sourceConditionalNoisePositiveAverage P X f (Y ω)) :=
    (sourceConditionalNoisePositiveAverage_measurable P X hX f hf).comp hY
  apply sourcePositiveConditional_unique P B hB (fun ω => f (X ω,Y ω)) _ _
    (sourcePositiveCandidate_measurable P B hB _ hm) hg
    (sourcePositiveCandidate_setLIntegral_eq P B hB _ hm)
  intro A hA
  have hz : Measurable[B] (A.indicator (fun _ => (1:ℝ≥0∞))) :=
    measurable_const.indicator hA
  have ht := sourceConditionalNoise_positive_multiplier_identity P B hB X Y _ hX hY hz hIndep f hf
  have hl : (fun ω => f (X ω,Y ω)*A.indicator (fun _ => (1:ℝ≥0∞)) ω)=
      A.indicator (fun ω => f (X ω,Y ω)) := by
    funext ω; by_cases h : ω ∈ A <;> simp [Set.indicator,h]
  have hr : (fun ω => sourceConditionalNoisePositiveAverage P X f (Y ω)*
      A.indicator (fun _ => (1:ℝ≥0∞)) ω)=
      A.indicator (fun ω => sourceConditionalNoisePositiveAverage P X f (Y ω)) := by
    funext ω; by_cases h : ω ∈ A <;> simp [Set.indicator,h]
  rw [hl,hr,lintegral_indicator (hB A hA),lintegral_indicator (hB A hA)] at ht
  exact ht.symm

end ProSto.Conditioning
