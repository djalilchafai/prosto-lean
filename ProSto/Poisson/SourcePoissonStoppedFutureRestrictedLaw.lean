import ProSto.Poisson.SourcePoissonStoppedShiftRestrictedLaw
import ProSto.Poisson.SourcePoissonStoppedCountStoppingMeasurable
import ProSto.Poisson.SourcePoissonStoppedFutureReconstruction

/-! Source `strong:markov:pp`: actual future law on every finite/count/past
event, including null events. The count-event stopping measurability and
future reconstruction are derived, rather than supplied as hypotheses. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_stopped_future_restricted_law
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime (sourcePoissonNaturalFiltration E hE) T)
    (m : ℕ) (A : Set Ω)
    (hA : MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] A) :
    (P.restrict (A ∩ {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m})).map
      (sourcePoissonStoppedFuture E T) =
        P (A ∩ {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m}) • sourcePoissonStartedLaw rate m := by
  let H := A ∩ {ω | T ω < ∞ ∧ sourcePoissonStoppedCount E T ω = m}
  let B := A ∩ {ω | sourcePoissonStoppedCount E T ω = m}
  have hTm : Measurable T := hT.measurable'
  have hNm := measurable_sourcePoissonStoppedCount E hE T hTm
  have hH : MeasurableSet H := hA.1.inter ((measurableSet_lt hTm measurable_const).inter
    ((measurableSet_singleton m).preimage hNm))
  have hB : MeasurableSet[sourcePoissonStoppingSigma (sourcePoissonNaturalFiltration E hE) T hT] B :=
    hA.inter ((measurableSet_singleton m).preimage (sourcePoissonStoppedCount_stopping_measurable E hE T hT))
  have he : B ∩ {ω | T ω < ∞} = H := by
    ext ω
    simp only [B, H, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have hshift : (P.restrict H).map (sourcePoissonStoppedShift E T) = P H • sourcePoissonProcessLaw rate := by
    simpa only [he] using sourcePoisson_stopped_shift_restricted_law P E hE rate hr hlaw hind T hT B hB
  have hrec : sourcePoissonStoppedFuture E T =ᵐ[P.restrict H]
      fun ω => sourcePoissonAddStart m (sourcePoissonStoppedShift E T ω) := by
    filter_upwards [ae_restrict_of_ae (sourcePoisson_stopped_future_reconstruction_ae P E rate hr hlaw hind T),
      ae_restrict_mem hH] with ω hω hHω
    rw [hω hHω.2.1, hHω.2.2]
  have hsf := measurable_sourcePoissonStoppedShift E hE T hTm
  calc
    (P.restrict H).map (sourcePoissonStoppedFuture E T) =
        (P.restrict H).map (fun ω => sourcePoissonAddStart m (sourcePoissonStoppedShift E T ω)) :=
      Measure.map_congr hrec
    _ = ((P.restrict H).map (sourcePoissonStoppedShift E T)).map (sourcePoissonAddStart m) := by
      rw [Measure.map_map (measurable_sourcePoissonAddStart m) hsf]
      rfl
    _ = (P H • sourcePoissonProcessLaw rate).map (sourcePoissonAddStart m) := by rw [hshift]
    _ = P H • sourcePoissonStartedLaw rate m := by
      rw [Measure.map_smul (P H) (measurable_sourcePoissonAddStart m).aemeasurable]
      rfl

end ProSto.Poisson
