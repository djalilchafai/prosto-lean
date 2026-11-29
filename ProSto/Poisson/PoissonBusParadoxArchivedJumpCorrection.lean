import ProSto.Poisson.PoissonBusParadoxResidualIid

/-! Archived1137–1138 calls the residual iid durations "temps de saut".
The iid statement is correct, but literal jump times are their cumulative
sums. This file keeps that distinction and supplies an actual countermodel
to identifying the second duration itself with the second jump time. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonBus_residual_arrival_corrected (t : ℝ≥0) (w : ℕ → ℝ) (n : ℕ) :
    sourcePoissonArrival (poissonBusResidualSequence t w) (n+1)=
      sourcePoissonArrival w (sourcePoissonCount w t+n+1)-t := by
  rw [poissonBus_residual_eq_actual]
  exact sourcePoissonResidual_arrival_succ w (sourcePoissonCount w t) n t

theorem poissonBus_archived_duration_as_jump_counterexample :
    IsProbabilityMeasure (sourcePoissonWaitLaw 1) ∧
    (∀ᵐ w ∂sourcePoissonWaitLaw 1, poissonBusResidualSequence 0 w 1 < sourcePoissonArrival w 2) ∧
    (sourcePoissonWaitLaw 1) {w | poissonBusResidualSequence 0 w 1=sourcePoissonArrival w 2}=0 := by
  letI := sourcePoissonWaitLaw_isProbability 1 (by norm_num)
  have hstrict : ∀ᵐ w ∂sourcePoissonWaitLaw 1,
      poissonBusResidualSequence 0 w 1 < sourcePoissonArrival w 2 := by
    filter_upwards [sourcePoissonWaitLaw_good_ae 1 (by norm_num)] with w hw
    have hN : sourcePoissonCount w 0=0 := by
      apply (sourcePoissonCount_eq_iff_bracket w 0 le_rfl hw.1 hw.2 0).mpr
      exact ⟨by simp [sourcePoissonArrival],by simpa [sourcePoissonArrival] using hw.1 0⟩
    simp [poissonBusResidualSequence,hN,sourcePoissonArrival,Finset.sum_range_succ] <;>
      linarith [hw.1 0]
  refine ⟨inferInstance,hstrict,?_⟩
  rw [measure_eq_zero_iff_ae_notMem]
  exact hstrict.mono (fun _ h => ne_of_lt h)

end ProSto.Poisson
