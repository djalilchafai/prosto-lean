import ProSto.Brownian.SourceFilteredBrownian
import ProSto.Brownian.SourceBrownianStoppedShiftRestrictedLaw
import ProSto.Brownian.BrownianConditionalIndependenceNormalization
import ProSto.Brownian.SourceBrownianStoppedValueAEMeasurable

/-! An explicitly labelled AE companion to `strong:markov:bm` (999–1076).
All original conditional path-law and independence assertions are retained
for the actual shifted path and the literal ambient stopping sigma-algebra,
including arbitrary possibly infinite stopping times and null past events.

This endpoint does NOT claim literal raw measurability of actual B_T or
B_(T+t). Almost-sure path continuity gives only an AE measurable actual path
on an incomplete ambient space; the source proof's raw measurability sentence
needs a convention beyond the displayed hypotheses. The stopped value has a
representative measurable in the literal stopping field. No completion
hypothesis or pathwise continuous modification premise has been added.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

theorem bm_strong_markov_ae_companion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hB : IsSourceFilteredBrownian d P F B)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T)
    (hpos : 0 < P {ω | T ω < ∞}) :
    AEMeasurable (sourceBrownianStoppedFuture B T) P ∧
    AEStronglyMeasurable[sourcePoissonStoppingSigma F T hT] (sourceBrownianStoppedValue B T) P ∧
    (∀ A : Set Ω, MeasurableSet[sourcePoissonStoppingSigma F T hT] A →
      (P.restrict (A ∩ {ω | T ω < ∞})).map (sourceBrownianStoppedShift B T) =
        P (A ∩ {ω | T ω < ∞}) • P.map (fun ω t => B t ω)) ∧
    HasLaw (sourceBrownianStoppedShift B T) (P.map (fun ω t => B t ω))
      (ProbabilityTheory.cond P {ω | T ω < ∞}) ∧
    Indep (MeasurableSpace.comap (sourceBrownianStoppedShift B T) inferInstance)
      (sourcePoissonStoppingSigma F T hT) (ProbabilityTheory.cond P {ω | T ω < ∞}) ∧
    IndepFun (sourceBrownianStoppedShift B T) (sourceBrownianStoppedValue B T)
      (ProbabilityTheory.cond P {ω | T ω < ∞}) ∧
    (∀ᵐ ω ∂ProbabilityTheory.cond P {ω | T ω < ∞}, Continuous (sourceBrownianStoppedShift B T ω)) ∧
    (∀ ω, sourceBrownianStoppedShift B T ω 0 = 0) := by
  have hBm (t : ℝ≥0) : Measurable (B t) := (hB.adapted t).mono (F.le t) le_rfl
  have hm := sourceBrownianStoppedValue_aestronglyMeasurable_stopping P F B hB.adapted hB.continuous_ae T hT
  have hpath : sourceBrownianDeterministicShift B 0 =ᵐ[P] (fun ω t => B t ω) := by
    filter_upwards [hB.zero_ae] with ω hω
    funext t
    simp only [sourceBrownianDeterministicShift, zero_add, hω, sub_zero]
  have hraw (A : Set Ω) (hA : MeasurableSet[sourcePoissonStoppingSigma F T hT] A) :
      (P.restrict (A ∩ {ω | T ω < ∞})).map (sourceBrownianStoppedShift B T) =
        P (A ∩ {ω | T ω < ∞}) • P.map (fun ω t => B t ω) := by
    rw [filtered_stationary_stopped_shift_restricted_law P F B hB.adapted hB.continuous_ae
      (sourceBrownianGaussian d) hB.increment_indep_le hB.increment_law_le T hT A hA,
      Measure.map_congr hpath]
  have hC : MeasurableSet {ω | T ω < ∞} := by
    rw [sourcePoisson_finite_stop_union]
    exact MeasurableSet.iUnion fun n => F.le _ _ (hT (n : ℝ≥0))
  have hn := brownian_conditional_independence_of_restricted_maps
    (sourcePoissonStoppingSigma F T hT) P (sourcePoissonStoppingSigma_le F T hT)
    {ω | T ω < ∞} hC
    (sourceBrownianStoppedShift B T)
    (sourceBrownianStoppedShift_aemeasurable P B hBm hB.continuous_ae T hT.measurable')
    (P.map (fun ω t => B t ω)) hraw hpos.ne'
  have hrep : IndepFun (sourceBrownianStoppedShift B T) (hm.mk (sourceBrownianStoppedValue B T))
      (ProbabilityTheory.cond P {ω | T ω < ∞}) := by
    apply (IndepFun_iff_Indep _ _ _).mpr
    exact indep_of_indep_of_le_right hn.2 hm.measurable_mk.comap_le
  have hBt : IndepFun (sourceBrownianStoppedShift B T) (sourceBrownianStoppedValue B T)
      (ProbabilityTheory.cond P {ω | T ω < ∞}) :=
    hrep.congr Filter.EventuallyEq.rfl
      (ProbabilityTheory.cond_absolutelyContinuous.ae_eq hm.ae_eq_mk).symm
  refine ⟨sourceBrownianStoppedFuture_aemeasurable P B hBm hB.continuous_ae T hT.measurable',
    hm, hraw, hn.1, hn.2, hBt, ?_, ?_⟩
  · filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le hB.continuous_ae] with ω hω
    exact sourceBrownianStoppedShift_continuous B T ω hω
  · intro ω
    exact sub_self _

end ProSto.Brownian
