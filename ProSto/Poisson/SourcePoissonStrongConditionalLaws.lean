import ProSto.Poisson.SourcePoissonStoppedFutureRestrictedLaw
import ProSto.Poisson.PoissonConditionalIndependenceNormalization

/-! All normalized conditional assertions of source `strong:markov:pp`.
Only the conditioning event's positive mass is required; no finiteness
assumption on the original stopping time is added. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_stopped_shift_conditioned_law_independence
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T)
    (hpos : P {ω | T ω < ∞} ≠ 0) :
    HasLaw (sourcePoissonStoppedShift E T) (sourcePoissonProcessLaw rate)
      (ProbabilityTheory.cond P {ω | T ω < ∞}) ∧
    Indep (MeasurableSpace.comap (sourcePoissonStoppedShift E T) inferInstance)
      (sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT)
      (ProbabilityTheory.cond P {ω | T ω < ∞}) ∧
    IndepFun (sourcePoissonStoppedShift E T) (sourcePoissonStoppedCount E T)
      (ProbabilityTheory.cond P {ω | T ω < ∞}) := by
  have hTm : Measurable T := hT.measurable'
  have hn := poisson_conditional_independence_of_restricted_maps
    (sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT) P
    (sourcePoissonStoppingSigma_le _ _ _) {ω | T ω < ∞}
    (measurableSet_lt hTm measurable_const)
    (sourcePoissonStoppedShift E T) (measurable_sourcePoissonStoppedShift E hE T hTm)
    (sourcePoissonProcessLaw rate)
    (fun A hA => sourcePoisson_stopped_shift_restricted_law P E hE rate hr hlaw hind T hT A hA) hpos
  refine ⟨hn.1, hn.2, ?_⟩
  apply (IndepFun_iff_Indep _ _ _).mpr
  exact indep_of_indep_of_le_right hn.2 (sourcePoissonStoppedCount_stopping_measurable E hE T hT).comap_le

theorem sourcePoisson_stopped_future_conditioned_law_independence
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T)
    (m : ℕ) (hpos : P {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m} ≠ 0) :
    HasLaw (sourcePoissonStoppedFuture E T) (sourcePoissonStartedLaw rate m)
      (ProbabilityTheory.cond P {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m}) ∧
    Indep (MeasurableSpace.comap (sourcePoissonStoppedFuture E T) inferInstance)
      (sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT)
      (ProbabilityTheory.cond P {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m}) := by
  have hTm : Measurable T := hT.measurable'
  exact poisson_conditional_independence_of_restricted_maps
    (sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT) P
    (sourcePoissonStoppingSigma_le _ _ _) {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m}
    ((measurableSet_lt hTm measurable_const).inter ((measurableSet_singleton m).preimage
      (measurable_sourcePoissonStoppedCount E hE T hTm)))
    (sourcePoissonStoppedFuture E T) (measurable_sourcePoissonStoppedFuture E hE T hTm)
    (sourcePoissonStartedLaw rate m)
    (fun A hA => sourcePoisson_stopped_future_restricted_law P E hE rate hr hlaw hind T hT m A hA) hpos

end ProSto.Poisson
