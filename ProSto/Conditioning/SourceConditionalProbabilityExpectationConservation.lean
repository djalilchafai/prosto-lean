import ProSto.Conditioning.SourceConditionalMarkov

/-! Exact expectation-conservation consequence for the conditional event
probability introduced at `ch-conditionnement.tex:claim-155-51`. -/

open MeasureTheory
namespace ProSto.Conditioning

/-- The conditional probability of an event, defined as the source
conditional expectation of its indicator, has expectation equal to the
original probability of that event. -/
theorem sourceConditionalEventProbability_integral_eq_probability
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (A : Set Ω) (hA : @NullMeasurableSet Ω mΩ A P) :
    (∫ ω, sourceConditionalEventProbability (mΩ := mΩ) P B hB A hA ω ∂P) =
      P.real A := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨_, _, _, hTests⟩ :=
    sourceConditionalEventProbability_properties (mΩ := mΩ) P B hB A hA
  have h := hTests Set.univ MeasurableSet.univ
  simpa [Measure.real] using h

end ProSto.Conditioning
