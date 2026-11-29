import ProSto.Conditioning.SourceConditionalEnlargementSigned
import ProSto.Conditioning.SourceConditionalMarkov
import ProSto.Conditioning.SourceConditionalIndependentMean

/-! An independent C-event can be pulled out of an original conditional
mean as its ordinary probability. This is proved by the printed rectangle
tests, not an assumed conditional-independence or regular-kernel contract. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace ProSto.Conditioning

 theorem sourceSignedCandidate_enlargement_conditional_event
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B C : MeasurableSpace Ω) (hB : B ≤ mΩ) (hC : C ≤ mΩ)
    (X : Ω → ℝ) (hX : Integrable X P)
    (hIndep : Indep C (MeasurableSpace.comap X inferInstance ⊔ B) P)
    (D : Set Ω) (hD : MeasurableSet[C] D) :
    letI : MeasurableSpace Ω := mΩ
    sourceSignedConditionalCandidate P B hB (D.indicator X) (hX.indicator (hC D hD)) =ᵐ[P]
      fun ω => P.real D*sourceSignedConditionalCandidate P B hB X hX ω := by
  letI : MeasurableSpace Ω := mΩ
  have hy := sourceSignedCandidate_properties P B hB X hX
  obtain ⟨hz,hzi,hzt⟩ := sourceSignedCandidate_properties P B hB _ (hX.indicator (hC D hD))
  apply sourceSignedConditional_unique P B hB (D.indicator X) _ _ hz
    (measurable_const.mul hy.1) hzi (hy.2.1.const_mul (P.real D)) hzt
  intro A hA
  have hfactor := (sourceSignedCandidate_enlargement_rectangle_chain P B C hB hC X hX hIndep A D hA hD).1
  calc
    _ = P.real D*(∫ ω in A, sourceSignedConditionalCandidate P B hB X hX ω ∂P) := integral_const_mul _ _
    _ = P.real D*(∫ ω in A, X ω ∂P) := by rw [hy.2.2 A hA]
    _ = ∫ ω in A ∩ D, X ω ∂P := hfactor.symm
    _ = ∫ ω in A, D.indicator X ω ∂P := by
      rw [sourceEnlargement_indicator_setIntegral P X D A (hC D hD),Set.inter_comm D A]

 theorem sourceConditionalEventProbability_independent_sigma
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B C : MeasurableSpace Ω) (hB : B ≤ mΩ) (hC : C ≤ mΩ)
    (hIndep : Indep C B P) (D : Set Ω) (hD : MeasurableSet[C] D) :
    sourceConditionalEventProbability (mΩ:=mΩ) P B hB D (hC D hD).nullMeasurableSet =ᵐ[P]
      fun _ => P.real D := by
  letI : MeasurableSpace Ω := mΩ
  have hm : Measurable[C] (D.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hD
  have hind := indep_of_indep_of_le_left hIndep hm.comap_le
  have he := sourceSignedCandidate_independent_mean P B hB (D.indicator (fun _ => (1:ℝ)))
    (sourceEventIndicator_integrable P D (hC D hD).nullMeasurableSet) hind
  have hi : (∫ ω, D.indicator (fun _ => (1:ℝ)) ω ∂P)=P.real D := by
    rw [integral_indicator (hC D hD),setIntegral_const]
    simp [Measure.real]
  simpa only [sourceConditionalEventProbability,hi] using he

end ProSto.Conditioning
