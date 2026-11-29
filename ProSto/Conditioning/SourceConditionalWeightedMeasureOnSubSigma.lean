import ProSto.Conditioning.SourceConditionalExpectationWeightedMeasure
import Mathlib.MeasureTheory.Measure.Trim

/-! Weighted measure on the conditioning σ-algebra of the original space,
`ch-conditionnement.tex`, lines 1191–1198. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace ProSto.Conditioning

/-- Weight the ambient probability by X before restricting to the
sub-σ-algebra. Thus the event integral uses the original, ambient-measurable
X even when X is not measurable for the sub-σ-algebra. -/
theorem source_conditional_weighted_measure_on_subsigma
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) (hint : (∫⁻ ω, X ω ∂P) < ∞) :
    let Q : @Measure Ω B := (@sourceConditionalWeightedMeasure Ω mΩ P X).trim hB
    IsFiniteMeasure Q ∧ Q ≪ P.trim hB ∧
    Q univ = (∫⁻ ω, X ω ∂P) ∧
    ∀ A : Set Ω, MeasurableSet[B] A →
      Q A = (∫⁻ ω in A, X ω ∂P) ∧
      Q A = (∫⁻ ω, A.indicator X ω ∂P) ∧
      (P A = 0 → Q A = 0) := by
  intro Q
  obtain ⟨_, hac, hval⟩ := @source_conditional_weighted_measure Ω mΩ P X hX hint
  have hQ (A : Set Ω) (hA : MeasurableSet[B] A) : Q A = ∫⁻ ω in A, X ω ∂P :=
    (trim_measurableSet_eq hB hA).trans (hval A (hB A hA))
  have huniv : Q univ = ∫⁻ ω, X ω ∂P := by simpa using hQ univ MeasurableSet.univ
  refine ⟨⟨huniv ▸ hint⟩, hac.trim hB, huniv, ?_⟩
  intro A hA
  refine ⟨hQ A hA, (hQ A hA).trans (lintegral_indicator (hB A hA) X).symm, ?_⟩
  intro hzero
  exact (hac.trim hB) ((trim_measurableSet_eq hB hA).trans hzero)

end ProSto.Conditioning
