import ProSto.Brownian.EnglishHittingTimeUnbounded
import ProSto.Brownian.BrownianSourceScalarExistence

/-! D10: the unqualified English footnote is false at level zero. The
French nonzero-level qualification is retained, on the actual original space. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

/-- Actual centered constructed Brownian model, with pointwise zero start. -/
def englishHittingZeroModel (t : ℝ≥0) (ω : PreBrownianNormalSample) : ℝ :=
  brownianSourceScalarModel t ω - brownianSourceScalarModel 0 ω

lemma englishHittingZeroModel_measurable (t : ℝ≥0) : Measurable (englishHittingZeroModel t) :=
  (brownianSourceScalarModel_measurable t).sub (brownianSourceScalarModel_measurable 0)

lemma englishHittingZeroModel_isBrownian :
    IsBrownianReal englishHittingZeroModel preBrownianNormalProduct := by
  have hB := brownianSourceScalarModel_isBrownian
  refine ⟨hB.toIsPreBrownianReal.congr ?_, ?_⟩
  · intro t
    filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    simp [englishHittingZeroModel, hω]
  · filter_upwards [hB.cont] with ω hω
    exact hω.sub continuous_const

lemma englishHittingZeroModel_firstHit (ω : PreBrownianNormalSample) :
    brownianLevelHittingTime englishHittingZeroModel 0 ω = 0 :=
  englishHitting_zero_of_start _ _ (sub_self _)

/-- Genuine source-model counterexample, with no supplied hitting-time law
or failure contract. Both the actual pointwise boundary and the stronger
essential-boundary failure are explicit. -/
theorem englishHitting_unqualified_footnote_counterexample :
    IsBrownianReal englishHittingZeroModel preBrownianNormalProduct ∧
    (∀ t, Measurable (englishHittingZeroModel t)) ∧
    (∀ ω, englishHittingZeroModel 0 ω = 0) ∧
    (∀ ω, brownianLevelHittingTime englishHittingZeroModel 0 ω = 0) ∧
    ¬ (∀ a : ℝ, ∀ M : ℝ≥0, ¬ ∀ᵐ ω ∂preBrownianNormalProduct,
      brownianLevelHittingTime englishHittingZeroModel a ω ≤ (M : ℝ≥0∞)) := by
  refine ⟨englishHittingZeroModel_isBrownian, englishHittingZeroModel_measurable,
    fun ω => sub_self _, englishHittingZeroModel_firstHit, ?_⟩
  intro h
  apply h 0 0
  exact Filter.Eventually.of_forall fun ω => by rw [englishHittingZeroModel_firstHit]; rfl

/-- Corrected source companion for any original Brownian probability space:
AE zero-level first hit, all nonzero-level tails positive, and all levels hit
in finite time. No completeness or pointwise-start hypothesis is added. -/
theorem englishHitting_corrected_source_companion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    (∀ a : ℝ, NullMeasurable (brownianLevelHittingTime B a) P) ∧
    (brownianLevelHittingTime B 0 =ᵐ[P] 0) ∧
    (∀ a : ℝ, a ≠ 0 → ∀ M : ℝ≥0,
      0 < P {ω | (M : ℝ≥0∞) < brownianLevelHittingTime B a ω}) ∧
    (∀ᵐ ω ∂P, ∀ a : ℝ, brownianLevelHittingTime B a ω < ∞ ∧
      B (brownianLevelHittingTime B a ω).toNNReal ω = a) :=
  ⟨englishHitting_nullMeasurable hB hm, englishHitting_zero_ae hB, frenchHitting_nonzero_tail_pos hB hm,
    brownianLevelHittingTime_finite_ae hB hm⟩

end
end ProSto.Brownian
