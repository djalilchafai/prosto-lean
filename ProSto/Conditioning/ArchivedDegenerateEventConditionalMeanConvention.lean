import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! The two archived degenerate-event conventions commented at
`ch-conditionnement.tex:claim-1219-181` (lines 1226–1227): zero on a null
event and ordinary expectation on a full event. The definition is available
only with a proof that the event is null or full; it makes no assertion for
intermediate event probabilities. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

/-- Archived conditional-mean convention, restricted to null or full events.
The zero case takes precedence, and the full-event branch uses the ordinary
expectation. -/
noncomputable def sourceArchivedDegenerateEventMean
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Integrable X P)
    (A : Set Ω) (hA : MeasurableSet A)
    (hDegenerate : P A = 0 ∨ P A = 1) : ℝ :=
  if P A = 0 then 0 else ∫ ω, X ω ∂P

theorem sourceArchivedDegenerateEventMean_null
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Integrable X P)
    (A : Set Ω) (hA : MeasurableSet A)
    (hDegenerate : P A = 0 ∨ P A = 1) (hNull : P A = 0) :
    sourceArchivedDegenerateEventMean P X hX A hA hDegenerate = 0 := by
  simp [sourceArchivedDegenerateEventMean, hNull]

theorem sourceArchivedDegenerateEventMean_full
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Integrable X P)
    (A : Set Ω) (hA : MeasurableSet A)
    (hDegenerate : P A = 0 ∨ P A = 1) (hFull : P A = 1) :
    sourceArchivedDegenerateEventMean P X hX A hA hDegenerate = ∫ ω, X ω ∂P := by
  have hne : P A ≠ 0 := by rw [hFull]; exact one_ne_zero
  simp [sourceArchivedDegenerateEventMean, hne]

end ProSto.Conditioning
