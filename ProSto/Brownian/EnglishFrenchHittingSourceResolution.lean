import ProSto.Brownian.EnglishHittingTimeRawBoundary
import ProSto.Brownian.EnglishHittingNegativeLevelBoundary
import ProSto.Brownian.EnglishHittingSourceCompanions

/-! Labelled resolution of D12 only: English715–724 versus French731–739.
Raw measurability is false without completion, even for an actual zero-start
French Brownian model. The all-real upper-supremum formula is false at
negative levels, already at a strictly positive deterministic horizon in an
actual canonical Brownian model. The completed-filtration, nonnegative-level
and signed-infimum companions are separate public statements. No neighboring
Lévy-density, tail, scaling, full-region or translation-group closure follows. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

theorem english_hitting_raw_measurability_source_counterexample :
    ∃ H : Set ℝ≥0,
      IsSourceFilteredBrownian 1 EnglishHittingRaw.P EnglishHittingRaw.F (RawNondegenerateBoundary.B H) ∧
      IsFrenchSourceBrownian 1 EnglishHittingRaw.P (RawNondegenerateBoundary.B H) ∧
      (∀ᵐ ω ∂EnglishHittingRaw.P, RawNondegenerateBoundary.B H 0 ω=0) ∧
      ¬ Measurable (brownianLevelHittingTime (EnglishHittingRaw.scalar H) 1) ∧
      ¬ IsStoppingTime EnglishHittingRaw.F (brownianLevelHittingTime (EnglishHittingRaw.scalar H) 1) ∧
      ¬ BrownianCompleteFiltration EnglishHittingRaw.P EnglishHittingRaw.F ∧
      ¬ EnglishHittingRaw.P.IsComplete ∧
      AEMeasurable (brownianLevelHittingTime (EnglishHittingRaw.scalar H) 1) EnglishHittingRaw.P :=
  EnglishHittingRaw.actual_source_counterexample

theorem english_hitting_negative_level_source_counterexample :
    IsFrenchSourceBrownian 1 EnglishNegativeHit.P (sourceWienerEvaluation 1) ∧
      (∀ᵐ ω ∂EnglishNegativeHit.P, EnglishNegativeHit.B 0 ω=0) ∧
      (∀ a : ℝ, ∀ t : ℝ≥0,
        MeasurableSet {ω | brownianLevelHittingTime EnglishNegativeHit.B a ω≤t} ∧
        MeasurableSet {ω | a≤ sourceRationalPathSup EnglishNegativeHit.B t ω}) ∧
      (∃ t : ℝ≥0, 0<t ∧
        EnglishNegativeHit.P {ω | brownianLevelHittingTime EnglishNegativeHit.B (-1) ω≤t}<1 ∧
        EnglishNegativeHit.P {ω | (-1 : ℝ)≤ sourceRationalPathSup EnglishNegativeHit.B t ω}=1) :=
  ⟨EnglishNegativeHit.actual_source_isFrench,EnglishNegativeHit.original_zero_start,
    EnglishNegativeHit.original_events_measurable,EnglishNegativeHit.negative_level_sup_probability_counterexample⟩

end ProSto.Brownian
