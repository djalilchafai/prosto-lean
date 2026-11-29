import ProSto.Poisson.SourcePoissonCountGlobalRightContinuity
import ProSto.Poisson.PoissonStoppingDyadicApproximation
import ProSto.Poisson.SourcePoissonStoppedPath

/-! The source right-continuity passage from dyadic upper stopping times
to the actual finite stopping time, at every future coordinate. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_stopped_shift_dyadic_tendsto {Ω : Type*}
    (E : ℕ → Ω → ℝ) (T : Ω → ℝ≥0∞) (ω : Ω) (hω : T ω < ∞) (t : ℝ≥0) :
    Tendsto (fun n => sourcePoissonStoppedShift E (poissonStoppingDyadic T n) ω t)
      atTop (𝓝 (sourcePoissonStoppedShift E T ω t)) := by
  have hn (n : ℕ) : poissonStoppingDyadic T n ω < ∞ :=
    (poissonStoppingDyadic_finite_iff T n ω).mpr hω
  have hlim := poissonStoppingDyadic_tendsto_finite T ω hω
  have hge (n : ℕ) : (T ω).toNNReal ≤ (poissonStoppingDyadic T n ω).toNNReal :=
    ENNReal.toNNReal_mono (hn n).ne (poissonStoppingDyadic_le T n ω)
  have htime (u : ℝ≥0) : Tendsto
      (fun n => (poissonStoppingDyadic T n ω).toNNReal + u)
      atTop (𝓝[Ici ((T ω).toNNReal + u)] ((T ω).toNNReal + u)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hlim.add_const u, Filter.Eventually.of_forall fun n => by simpa only [Set.mem_Ici, add_comm] using add_le_add_right (hge n) u⟩
  have hc (u : ℝ≥0) : Tendsto
      (fun n => sourcePoissonIidPath E ω ((poissonStoppingDyadic T n ω).toNNReal + u))
      atTop (𝓝 (sourcePoissonIidPath E ω ((T ω).toNNReal + u))) :=
    (sourcePoissonPath_rightContinuous_all (fun k => E k ω) ((T ω).toNNReal+u)).tendsto.comp (htime u)
  have hzero : Tendsto
      (fun n => sourcePoissonIidPath E ω (poissonStoppingDyadic T n ω).toNNReal)
      atTop (𝓝 (sourcePoissonIidPath E ω (T ω).toNNReal)) := by
    simpa only [add_zero] using hc 0
  have hsub := (hc t).sub hzero
  simpa only [sourcePoissonStoppedShift, sourcePoissonStoppedFuture, sourcePoissonStoppedCount,
    ite_eq_right hω.ne, ite_eq_right (hn _).ne] using hsub

end ProSto.Poisson
