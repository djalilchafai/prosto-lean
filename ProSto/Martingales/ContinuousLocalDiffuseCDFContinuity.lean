import ProSto.Martingales.ContinuousLocalDiffuseKernel
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Actual continuity of cumulative masses of finite atomless real measures,
including the zero measure. No density or pre-supplied continuity is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_atomless_cumulative_continuous (μ : Measure ℝ)
    [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (fun t : ℝ => μ (Iio t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let F : ℝ → ℝ → ℝ≥0∞ := fun s => (Iio s).indicator (fun _ => 1)
  have hh : Tendsto (fun s => ∫⁻ x, F s x ∂μ) (𝓝 t) (𝓝 (∫⁻ x, F t x ∂μ)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => (1 : ℝ≥0∞))
    · exact Eventually.of_forall (fun s => measurable_const.indicator measurableSet_Iio)
    · exact Eventually.of_forall (fun s => Eventually.of_forall (fun x =>
        indicator_le_self' (fun _ _ => bot_le) x))
    · simpa using measure_ne_top μ univ
    · filter_upwards [μ.ae_ne t] with x hxt
      rcases lt_or_gt_of_ne hxt with hx | hx
      · apply Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [eventually_gt_nhds hx] with s hs
        simp only [F]
        rw [indicator_of_mem (show x ∈ Iio t from hx),indicator_of_mem (show x ∈ Iio s from hs)]
      · apply Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [eventually_lt_nhds hx] with s hs
        simp only [F]
        rw [indicator_of_notMem (show x ∉ Iio t from not_lt_of_ge hx.le),
          indicator_of_notMem (show x ∉ Iio s from not_lt_of_ge hs.le)]
  change Tendsto (fun s : ℝ => μ (Iio s)) (𝓝 t) (𝓝 (μ (Iio t)))
  simpa [F] using hh

 theorem continuousLocal_atomless_cumulative_real_continuous (μ : Measure ℝ)
    [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (fun t : ℝ => (μ (Iio t)).toReal) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ (Iio t))).comp
    (f := fun r : ℝ => μ (Iio r)) (x := t)
    (continuousLocal_atomless_cumulative_continuous μ).continuousAt

end
end ProSto.Martingales
