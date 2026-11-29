import ProSto.Conditioning.SourceConditionalProbabilityExpectationConservation

/-! Source-facing package for the definition of conditional event probability
in `ch-conditionnement.tex:claim-155-52`. -/

open MeasureTheory
namespace ProSto.Conditioning

/-- Conditional probability of an event is the constructed source conditional
expectation of its indicator; it is measurable for the conditioning sigma
algebra and has the original event probability as its expectation. -/
theorem sourceConditionalEventProbability_definition_and_expectation
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (A : Set Ω) (hA : @NullMeasurableSet Ω mΩ A P) :
    sourceConditionalEventProbability (mΩ := mΩ) P B hB A hA =
      sourceSignedConditionalCandidate P B hB (A.indicator (fun _ => (1 : ℝ)))
        (sourceEventIndicator_integrable P A hA) ∧
    Measurable[B] (sourceConditionalEventProbability (mΩ := mΩ) P B hB A hA) ∧
    (∫ ω, sourceConditionalEventProbability (mΩ := mΩ) P B hB A hA ω ∂P) =
      P.real A := by
  refine ⟨rfl, (sourceConditionalEventProbability_properties
    (mΩ := mΩ) P B hB A hA).1, ?_⟩
  exact sourceConditionalEventProbability_integral_eq_probability P B hB A hA

end ProSto.Conditioning
