import ProSto.Conditioning.ConditionalLawEventIndicatorFiberIdentity
import ProSto.Conditioning.DiscreteConditionalProbabilityRatioSource

/-! The final event-evaluation statement of
`ch-conditionnement.tex:claim-1245-184` (lines 1245–1260): the conditional law
on A assigns C the original conditional probability of `X ∈ C`. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

theorem sourceConditionalLaw_event_apply_eq_conditionalProbability
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (hX : Measurable X)
    (A : Set Ω) (hA : MeasurableSet A) (hPA : 0 < P A)
    (C : Set E) (hC : MeasurableSet C) :
    sourceConditionalLawOnEvent P X A C = P[X ⁻¹' C | A] := by
  rw [sourceConditionalLawOnEvent, Measure.map_apply hX hC]

end ProSto.Conditioning
