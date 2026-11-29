import ProSto.Basics.IidRealLILSuccessiveExitStopping
import ProSto.Basics.IidRealLILStoppedBrownian

/-! Pathwise identification of the actual successor stop with the elapsed
first hit in the actual shifted path. This includes level zero: the maximum
with the current stop prevents a spurious return to absolute time zero.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILShiftedAfterStop {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (T : Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) : ℝ := scalarBrownianStoppedShift B T ω t

theorem iidRealLILAfterStopDisplacement_after {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0∞) (ω : Ω) (hf : T ω ≠ ∞) (t : ℝ≥0) :
    iidRealLILAfterStopDisplacement B T ((T ω).toNNReal + t) ω =
      iidRealLILShiftedAfterStop B T t ω := by
  have ht : T ω ≤ (((T ω).toNNReal + t : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hf, ENNReal.coe_le_coe]
    exact le_add_of_nonneg_right t.property
  simp only [iidRealLILAfterStopDisplacement, iidRealLILStoppedAt, min_eq_left ht,
    iidRealLILShiftedAfterStop, scalarBrownianStoppedShift, sourceBrownianStoppedShift,
    sourceBrownianStoppedFuture, sourceBrownianStoppedValue, ite_eq_right hf, add_zero]
  rfl

theorem iidRealLIL_successive_level_shift {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0∞) (ω : Ω)
    (hc : Continuous (fun t => B t ω)) (hf : T ω ≠ ∞) (r : ℝ)
    (hD : brownianLevelHittingTime (iidRealLILShiftedAfterStop B T) r ω ≠ ∞) :
    max (T ω) (brownianLevelHittingTime (iidRealLILAfterStopDisplacement B T) r ω) =
      T ω + brownianLevelHittingTime (iidRealLILShiftedAfterStop B T) r ω := by
  let C := iidRealLILAfterStopDisplacement B T
  let D := iidRealLILShiftedAfterStop B T
  let τ := brownianLevelHittingTime C r ω
  let η := brownianLevelHittingTime D r ω
  let u := (T ω).toNNReal
  have hηfin : η ≠ ∞ := hD
  change max (T ω) τ = T ω + η
  have hDc : Continuous (fun t => D t ω) := by
    have he : (fun t => D t ω) = fun t => B (u+t) ω - B u ω := by
      funext t
      simp [D, iidRealLILShiftedAfterStop, scalarBrownianStoppedShift,
        sourceBrownianStoppedShift, sourceBrownianStoppedFuture, sourceBrownianStoppedValue, hf, u]
    rw [he]
    exact (hc.comp (continuous_const.add continuous_id)).sub continuous_const
  have hη : D η.toNNReal ω = r := brownianLevelHittingTime_hit D r ω hDc hD
  have hC_hit : C (u + η.toNNReal) ω = r :=
    (iidRealLILAfterStopDisplacement_after B T ω hf _).trans hη
  have hτle : τ ≤ ((u + η.toNNReal : ℝ≥0) : ℝ≥0∞) :=
    brownianLevelHittingTime_le_of_hit C r ω _ hC_hit
  have hτfin : τ ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hτle
  have hτhit : C τ.toNNReal ω = r := brownianLevelHittingTime_hit C r ω
    (iidRealLILAfterStopDisplacement_continuous B T ω hc) hτfin
  apply le_antisymm
  · rw [← ENNReal.coe_toNNReal hf, ← ENNReal.coe_toNNReal hηfin, ← ENNReal.coe_add]
    exact max_le (ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right η.toNNReal.property)) hτle
  · by_cases hr : r = 0
    · have hzero : η = 0 := by
        apply le_antisymm
        · have hh := brownianLevelHittingTime_le_of_hit D r ω 0 (by
            simp [D, iidRealLILShiftedAfterStop, scalarBrownianStoppedShift,
              sourceBrownianStoppedShift, sourceBrownianStoppedFuture,
              sourceBrownianStoppedValue, hr])
          simpa using hh
        · exact bot_le
      rw [hzero, add_zero]
      exact le_max_left _ _
    · have huτ : u ≤ τ.toNNReal := by
        by_contra h
        have hbefore : ((τ.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ T ω := by
          rw [← ENNReal.coe_toNNReal hf, ENNReal.coe_le_coe]
          exact (lt_of_not_ge h).le
        have hh := iidRealLILAfterStopDisplacement_before B T ω _ hbefore
        exact hr (hτhit.symm.trans hh)
      have hhit : D (τ.toNNReal-u) ω = r := by
        have hh := iidRealLILAfterStopDisplacement_after B T ω hf (τ.toNNReal-u)
        rw [add_tsub_cancel_of_le huτ] at hh
        exact hh.symm.trans hτhit
      have hηle := brownianLevelHittingTime_le_of_hit D r ω (τ.toNNReal-u) hhit
      have hηreal : η.toNNReal ≤ τ.toNNReal-u :=
        ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal hD).trans_le hηle)
      have hle : T ω + η ≤ τ := by
        rw [← ENNReal.coe_toNNReal hf, ← ENNReal.coe_toNNReal hηfin,
          ← ENNReal.coe_add, ← ENNReal.coe_toNNReal hτfin, ENNReal.coe_le_coe]
        simpa only [u, add_comm] using
          ((add_le_add_left hηreal u).trans_eq (by
            simpa only [add_comm] using add_tsub_cancel_of_le huτ))
      exact hle.trans (le_max_right _ _)

theorem iidRealLIL_successive_interval_shift {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0∞) (a b : Ω → ℝ≥0) (ω : Ω)
    (hc : Continuous (fun t => B t ω)) (hf : T ω ≠ ∞)
    (hD : ∀ r : ℝ, brownianLevelHittingTime (iidRealLILShiftedAfterStop B T) r ω ≠ ∞) :
    iidRealLILSuccessiveExit B T a b ω =
      T ω + iidRealLILIntervalExit (iidRealLILShiftedAfterStop B T) (a ω) (b ω) ω := by
  unfold iidRealLILSuccessiveExit iidRealLILIntervalExit
  rw [max_min_distrib_left,
    iidRealLIL_successive_level_shift B T ω hc hf (-(a ω : ℝ)) (hD _),
    iidRealLIL_successive_level_shift B T ω hc hf (b ω : ℝ) (hD _), ← add_min]

end ProSto.Basics
