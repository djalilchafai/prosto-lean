import ProSto.Conditioning.SourceSignedConditionalBasicProperties

/-! Both source tower identities540–549 for actual original-space L1
inputs. All intermediate conditional candidates' integrability is derived
from the source construction; no raw measurable X premise is added. -/
open MeasureTheory Filter
noncomputable section
namespace ProSto.Conditioning

 theorem sourceSignedCandidate_tower_coarse
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B G : MeasurableSpace Ω) (hBG : B ≤ G) (hG : G ≤ mΩ)
    (X : Ω → ℝ) (hX : Integrable X P) :
    sourceSignedConditionalCandidate P B (hBG.trans hG)
      (sourceSignedConditionalCandidate P G hG X hX)
      (sourceSignedCandidate_properties P G hG X hX).2.1 =ᵐ[P]
        sourceSignedConditionalCandidate P B (hBG.trans hG) X hX := by
  letI : MeasurableSpace Ω := mΩ
  let Y := sourceSignedConditionalCandidate P G hG X hX
  have hiY : Integrable Y P := (sourceSignedCandidate_properties P G hG X hX).2.1
  obtain ⟨hm,hi,ht⟩ := sourceSignedCandidate_properties P B (hBG.trans hG) Y hiY
  obtain ⟨hm',hi',ht'⟩ := sourceSignedCandidate_properties P B (hBG.trans hG) X hX
  apply sourceSignedConditional_unique P B (hBG.trans hG) X _ _ hm hm' hi hi' _ ht'
  intro A hA
  exact (ht A hA).trans ((sourceSignedCandidate_properties P G hG X hX).2.2 A (hBG A hA))

 theorem sourceSignedCandidate_tower_fine
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B G : MeasurableSpace Ω) (hBG : B ≤ G) (hG : G ≤ mΩ)
    (X : Ω → ℝ) (hX : Integrable X P) :
    sourceSignedConditionalCandidate P G hG
      (sourceSignedConditionalCandidate P B (hBG.trans hG) X hX)
      (sourceSignedCandidate_properties P B (hBG.trans hG) X hX).2.1 =ᵐ[P]
        sourceSignedConditionalCandidate P B (hBG.trans hG) X hX := by
  letI : MeasurableSpace Ω := mΩ
  exact sourceSignedCandidate_projection P G hG _ _
    ((sourceSignedCandidate_properties P B (hBG.trans hG) X hX).1.mono hBG le_rfl)

 theorem sourceSignedCandidate_tower
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B G : MeasurableSpace Ω) (hBG : B ≤ G) (hG : G ≤ mΩ)
    (X : Ω → ℝ) (hX : Integrable X P) :
    ∀ᵐ ω ∂P,
      sourceSignedConditionalCandidate P B (hBG.trans hG)
        (sourceSignedConditionalCandidate P G hG X hX)
        (sourceSignedCandidate_properties P G hG X hX).2.1 ω =
          sourceSignedConditionalCandidate P B (hBG.trans hG) X hX ω ∧
      sourceSignedConditionalCandidate P G hG
        (sourceSignedConditionalCandidate P B (hBG.trans hG) X hX)
        (sourceSignedCandidate_properties P B (hBG.trans hG) X hX).2.1 ω =
          sourceSignedConditionalCandidate P B (hBG.trans hG) X hX ω := by
  letI : MeasurableSpace Ω := mΩ
  exact (sourceSignedCandidate_tower_coarse P B G hBG hG X hX).and
    (sourceSignedCandidate_tower_fine P B G hBG hG X hX)

end ProSto.Conditioning
