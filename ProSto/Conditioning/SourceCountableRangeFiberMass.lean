import ProSto.Conditioning.SourceCountableValuedSigmaDiscrete

/-! The level sets of a measurable countably-valued variable form a complete
probability system: their masses sum to one. This supplies the countable-mass
clause in `ch-conditionnement.tex:claim-207-58` for discrete observations. -/

open MeasureTheory Set
set_option linter.style.haveILetI false

namespace ProSto.Conditioning

/-- For a measurable countably-valued observation, the masses of all attained
value fibers sum to one. -/
theorem source_countableRange_fibers_probability_sum
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → E) (hY : Measurable Y) (hRange : (Set.range Y).Countable) :
    (∑' y : Set.range Y, P (Y ⁻¹' ({(y : E)} : Set E))) = 1 := by
  classical
  letI : Countable (Set.range Y) := hRange.to_subtype
  have hDisj := source_countableRange_fibers_pairwise_disjoint Y
  have hMeas (y : Set.range Y) :
      MeasurableSet (Y ⁻¹' ({(y : E)} : Set E)) :=
    source_countableRange_fibers_measurable Y hY y
  rw [← measure_iUnion hDisj hMeas,
    source_countableRange_fibers_complete Y hRange, measure_univ]

end ProSto.Conditioning
