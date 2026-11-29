import Mathlib.MeasureTheory.Measure.WithDensity

/-! Source occurrence `ch-conditionnement.tex:claim-1187-177`, lines
1187–1195. For a nonnegative extended observable with finite integral, its
weighted measure on the conditioning σ-algebra is finite and absolutely
continuous with respect to the original measure. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- The weighted measure `A ↦ ∫_A X dP` used in the Radon–Nikodym
construction of conditional expectation. -/
noncomputable def sourceConditionalWeightedMeasure
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ≥0∞) : Measure Ω := P.withDensity X

/-- Finiteness, absolute continuity, and the source integral formula for the
weighted measure of a nonnegative extended observable. -/
theorem source_conditional_weighted_measure
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ≥0∞) (_hX : Measurable X)
    (hInt : ∫⁻ ω, X ω ∂P < ∞) :
    IsFiniteMeasure (sourceConditionalWeightedMeasure P X) ∧
      sourceConditionalWeightedMeasure P X ≪ P ∧
      ∀ A : Set Ω, MeasurableSet A →
        sourceConditionalWeightedMeasure P X A = ∫⁻ ω in A, X ω ∂P := by
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [sourceConditionalWeightedMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact hInt
  · exact withDensity_absolutelyContinuous P X
  · intro A hA
    exact withDensity_apply X hA

end ProSto.Conditioning
