import ProSto.Conditioning.ConditionalExpectationTestGivenEventSourceKernel

/-! Measure-level law identity from the final sentences of
`ch-conditionnement.tex:claim-1245-183` (lines 1252–1258): conditioning X on A
and conditioning it on the event `{1_A = 1}` give the same pushforward measure.
This is only the event/indicator law identification; the following
conditional-probability consequence is treated separately. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

/-- The conditional law of a measurable random variable on the positive-mass
event A, represented as a pushforward of the original conditional measure. -/
noncomputable def sourceConditionalLawOnEvent
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : Ω → E) (A : Set Ω) : Measure E :=
  (P[| A]).map X

/-- The event `{1_A = 1}` is literally A, so the two conditional laws are
identical as measures on E. The strict positive-mass hypothesis makes both
conditional measures genuine probability measures. -/
theorem sourceConditionalLaw_event_eq_indicator_fiber
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (hX : Measurable X)
    (A : Set Ω) (hA : MeasurableSet A) (hPA : 0 < P A) :
    sourceConditionalLawOnEvent P X A =
      (P[| {ω | sourceBernoulliObservation A ω = 1}]).map X := by
  have hFiber : {ω | sourceBernoulliObservation A ω = 1} = A := by
    ext ω
    simp [sourceBernoulliObservation, Set.indicator]
  simp [sourceConditionalLawOnEvent, hFiber]

/-- Both representations in the preceding theorem are probability laws under
the source's positive-event assumption. -/
theorem sourceConditionalLaw_event_isProbability
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (hX : Measurable X)
    (A : Set Ω) (hA : MeasurableSet A) (hPA : 0 < P A) :
    IsProbabilityMeasure (sourceConditionalLawOnEvent P X A) ∧
      IsProbabilityMeasure ((P[| {ω | sourceBernoulliObservation A ω = 1}]).map X) := by
  have hFiber : {ω | sourceBernoulliObservation A ω = 1} = A := by
    ext ω
    simp [sourceBernoulliObservation, Set.indicator]
  have hcond : IsProbabilityMeasure (P[| A]) := cond_isProbabilityMeasure (ne_of_gt hPA)
  letI := hcond
  constructor
  · dsimp [sourceConditionalLawOnEvent]
    infer_instance
  · rw [hFiber]
    infer_instance

end ProSto.Conditioning
