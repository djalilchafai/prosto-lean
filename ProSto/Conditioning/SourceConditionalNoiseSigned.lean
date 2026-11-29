import ProSto.Conditioning.SourceConditionalNoiseSignedTests
import ProSto.Conditioning.SourceConditionalUniqueness
import ProSto.Conditioning.SourceSignedConditionalConstruction

/-! The signed independent-noise formula567–595 on its original L¹ input
class. No section, output, joint-law or conditional-candidate contract is
assumed. The bounded-multiplier proof is the printed Fubini route. -/
open MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace ProSto.Conditioning

 theorem sourceConditionalNoise_signed_source
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ) (hf : Measurable f) (hi : Integrable (fun ω => f (X ω,Y ω)) P) :
    letI : MeasurableSpace Ω := mΩ
    sourceSignedConditionalCandidate P B hB (fun ω => f (X ω,Y ω)) hi =ᵐ[P]
      fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω) := by
  letI : MeasurableSpace Ω := mΩ
  have hg : Measurable[B] (fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)) :=
    (sourceConditionalNoiseSignedAverage_measurable P X hX f hf).comp hY
  obtain ⟨hc,hci,hct⟩ := sourceSignedCandidate_properties P B hB _ hi
  apply sourceSignedConditional_unique P B hB (fun ω => f (X ω,Y ω)) _ _ hc hg hci
    (sourceConditionalNoise_signed_average_integrable P B hB X Y hX hY hIndep f hf hi) hct
  intro A hA
  have hz : Measurable[B] (A.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hA
  have hb : ∀ᵐ ω ∂P, ‖A.indicator (fun _ => (1:ℝ)) ω‖ ≤ 1 :=
    Eventually.of_forall fun ω => by by_cases h : ω ∈ A <;> simp [Set.indicator,h]
  have ht := (sourceConditionalNoise_signed_multiplier_identity P B hB X Y _ hX hY hz hIndep f hf hi 1 hb).2.2
  have hl : (fun ω => f (X ω,Y ω)*A.indicator (fun _ => (1:ℝ)) ω)=
      A.indicator (fun ω => f (X ω,Y ω)) := by
    funext ω; by_cases h : ω ∈ A <;> simp [Set.indicator,h]
  have hr : (fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)*
      A.indicator (fun _ => (1:ℝ)) ω)=
      A.indicator (fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)) := by
    funext ω; by_cases h : ω ∈ A <;> simp [Set.indicator,h]
  rw [hl,hr,integral_indicator (hB A hA),integral_indicator (hB A hA)] at ht
  exact ht.symm

end ProSto.Conditioning
