import ProSto.Martingales.ContinuousLocalLocalizedClockLimit
import ProSto.Martingales.ContinuousLocalLocalizerEventProbability
import ProSto.Martingales.ContinuousLocalLocalizationInMeasure

/-! The patched localized clock has the actual full source strict-mesh
QV limit. Escape probabilities and finite-grid equalities are derived
from the actual stopping sequence; no global mesh-limit contract is an
input. This remains an auxiliary-model assembly component. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_localizedClockLimit_actualQV {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} {L : SourceContinuousLocalizingSequence F P}
    (C : SourceLocalizedQuadraticClockFamily F P X L) :
    IsSourceContinuousQuadraticVariation F P X (continuousLocal_localizedClockLimit C) := by
  refine { adapted := continuousLocal_localizedClockLimit_adapted C
           continuous_ae := continuousLocal_localizedClockLimit_continuous C
           zero_ae := Eventually.of_forall (continuousLocal_localizedClockLimit_zero C)
           monotone_ae := continuousLocal_localizedClockLimit_monotone C
           mesh_limit := ?_ }
  intro T
  let E (n : ℕ) : Set Ω := {ω | (T : WithTop ℝ≥0) ≤ L.time n ω}
  have hE : Tendsto (fun n => P (E n)ᶜ) atTop (𝓝 0) := by
    simpa only [E,Set.compl_setOf,not_le] using continuousLocal_localizer_bad_event_probability L T
  apply continuousLocal_tendstoInMeasure_of_localized P
    (fun δ : IntervalPartition 0 (T : ℝ) => brownianPartitionQuadraticVariation (fun r => X r.toNNReal) δ)
    (continuousLocal_localizedClockLimit C T)
    (fun n δ => brownianPartitionQuadraticVariation (fun r => stoppedProcess X (L.time n) r.toNNReal) δ)
    (fun n => C.clock n T) E hE (fun n => (C.actualQV n).mesh_limit T)
  · intro n δ
    apply Eventually.of_forall
    intro ω hω
    unfold brownianPartitionQuadraticVariation
    apply Finset.sum_congr rfl
    intro i hi
    have hbound (j : ℕ) (hj : j ≤ δ.numSteps) : (δ.point j).toNNReal ≤ T :=
      (continuousLocal_strictPartitionGrid_mono δ hj).trans_eq (continuousLocal_strictPartitionGrid_last δ)
    have hsn : ((δ.point (i+1)).toNNReal : WithTop ℝ≥0) ≤ L.time n ω :=
      (WithTop.coe_le_coe.mpr (hbound (i+1) (by have := Finset.mem_range.mp hi;omega))).trans hω
    have hsi : ((δ.point i).toNNReal : WithTop ℝ≥0) ≤ L.time n ω :=
      (WithTop.coe_le_coe.mpr (hbound i (Finset.mem_range.mp hi).le)).trans hω
    dsimp only
    rw [stoppedProcess_eq_of_le hsn,stoppedProcess_eq_of_le hsi]
  · intro n
    exact (continuousLocal_localizedClockLimit_before_stop C).mono (fun ω hω hEω => hω n T hEω)

end
end ProSto.Martingales
