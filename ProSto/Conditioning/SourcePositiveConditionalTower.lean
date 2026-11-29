import ProSto.Conditioning.SourcePositiveConditionalBasicProperties

/-! Source composition540–549 for actual extended-positive candidates.
Both orders of conditioning are derived from the original event tests and
measurable projection, on arbitrary nested subtribus, including infinities. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourcePositiveCandidate_tower_coarse
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B G : MeasurableSpace Ω) (hBG : B ≤ G) (hG : G ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) :
    sourcePositiveConditionalCandidate P B (hBG.trans hG)
      (sourcePositiveConditionalCandidate P G hG X hX)
      ((sourcePositiveCandidate_measurable P G hG X hX).mono hG le_rfl) =ᵐ[P]
        sourcePositiveConditionalCandidate P B (hBG.trans hG) X hX := by
  letI : MeasurableSpace Ω := mΩ
  let Y := sourcePositiveConditionalCandidate P G hG X hX
  have hY : Measurable[mΩ] Y := (sourcePositiveCandidate_measurable P G hG X hX).mono hG le_rfl
  apply sourcePositiveConditional_unique P B (hBG.trans hG) X _ _
    (sourcePositiveCandidate_measurable P B (hBG.trans hG) Y hY)
    (sourcePositiveCandidate_measurable P B (hBG.trans hG) X hX)
    _ (sourcePositiveCandidate_setLIntegral_eq P B (hBG.trans hG) X hX)
  intro A hA
  exact (sourcePositiveCandidate_setLIntegral_eq P B (hBG.trans hG) Y hY A hA).trans
    (sourcePositiveCandidate_setLIntegral_eq P G hG X hX A (hBG A hA))

 theorem sourcePositiveCandidate_tower_fine
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B G : MeasurableSpace Ω) (hBG : B ≤ G) (hG : G ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) :
    sourcePositiveConditionalCandidate P G hG
      (sourcePositiveConditionalCandidate P B (hBG.trans hG) X hX)
      ((sourcePositiveCandidate_measurable P B (hBG.trans hG) X hX).mono (hBG.trans hG) le_rfl) =ᵐ[P]
        sourcePositiveConditionalCandidate P B (hBG.trans hG) X hX := by
  letI : MeasurableSpace Ω := mΩ
  exact sourcePositiveCandidate_projection P G hG _ _
    ((sourcePositiveCandidate_measurable P B (hBG.trans hG) X hX).mono hBG le_rfl)

 theorem sourcePositiveCandidate_tower
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B G : MeasurableSpace Ω) (hBG : B ≤ G) (hG : G ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) :
    ∀ᵐ ω ∂P,
      sourcePositiveConditionalCandidate P B (hBG.trans hG)
        (sourcePositiveConditionalCandidate P G hG X hX)
        ((sourcePositiveCandidate_measurable P G hG X hX).mono hG le_rfl) ω =
          sourcePositiveConditionalCandidate P B (hBG.trans hG) X hX ω ∧
      sourcePositiveConditionalCandidate P G hG
        (sourcePositiveConditionalCandidate P B (hBG.trans hG) X hX)
        ((sourcePositiveCandidate_measurable P B (hBG.trans hG) X hX).mono (hBG.trans hG) le_rfl) ω =
          sourcePositiveConditionalCandidate P B (hBG.trans hG) X hX ω := by
  letI : MeasurableSpace Ω := mΩ
  exact (sourcePositiveCandidate_tower_coarse P B G hBG hG X hX).and
    (sourcePositiveCandidate_tower_fine P B G hBG hG X hX)

end ProSto.Conditioning
