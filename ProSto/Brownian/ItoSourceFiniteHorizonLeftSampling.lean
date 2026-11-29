import ProSto.Brownian.ItoSourceFiniteTimeChart
import ProSto.Brownian.ItoSourceDyadicLeftTime
import ProSto.Brownian.ItoSourcePathwiseEnergy

/-! Actual dyadic left sampling on every finite physical time horizon.
The L2 approximation is proved for every càdlàg path from its countable
jump exception and the actual restricted Lebesgue time measure. It supplies
no random-integrand integral or expected-energy density contract. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

/-- The clock is defined at every real argument. Only its actual restriction
to (0,T] is used for finite-horizon approximation. -/
def itoSourceDyadicSampleTime (T : ℝ≥0) (n : ℕ) (r : ℝ) : ℝ≥0 :=
  itoSourceScaledTime T (itoSourceUnitDyadicLower n (itoSourceTimeChart T r))

lemma itoSourceDyadicSampleTime_measurable (T : ℝ≥0) (n : ℕ) :
    Measurable (itoSourceDyadicSampleTime T n) :=
  (itoSourceScaledTime_continuous T).measurable.comp
    ((itoSourceUnitDyadicLower_measurable n).comp (itoSourceTimeChart_continuous T).measurable)

lemma itoSourceDyadicSampleTime_bounds (T : ℝ≥0) (n : ℕ) {r : ℝ}
    (hr : r ∈ Ioc 0 (T : ℝ)) : itoSourceDyadicSampleTime T n r ≤ Real.toNNReal r := by
  have hT : 0 < T := by exact_mod_cast lt_of_lt_of_le hr.1 hr.2
  rw [← itoSourceScaledTime_chart_inverse hT hr]
  exact (itoSourceScaledTime_strictMono hT).monotone (itoSourceUnitDyadicLower_bounds n _).1

lemma itoSourceDyadicSampleTime_tendsto (T : ℝ≥0) {r : ℝ}
    (hr : r ∈ Ioc 0 (T : ℝ)) :
    Tendsto (fun n => itoSourceDyadicSampleTime T n r) atTop (𝓝 (Real.toNNReal r)) := by
  have hT : 0 < T := by exact_mod_cast lt_of_lt_of_le hr.1 hr.2
  rw [← itoSourceScaledTime_chart_inverse hT hr]
  exact (itoSourceScaledTime_continuous T).continuousAt.tendsto.comp
    (itoSourceUnitDyadicLower_tendsto _)

lemma itoSource_cadlag_finite_horizon_dyadic_ae
    (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))),
      Tendsto (fun n => f (itoSourceDyadicSampleTime T n r)) atTop
        (𝓝 (f (Real.toNNReal r))) := by
  have hu := itoSource_cadlag_left_sampling_time_ae (itoSourceChartTimeMeasure T)
    (f ∘ itoSourceScaledTime T) (itoSource_cadlag_scaled_time f hf T)
    itoSourceUnitDyadicLower (fun n t => (itoSourceUnitDyadicLower_bounds n t).1)
    itoSourceUnitDyadicLower_tendsto
  have hv := ae_of_ae_map (itoSourceTimeChart_continuous T).measurable.aemeasurable hu
  filter_upwards [hv, ae_restrict_mem measurableSet_Ioc] with r hr hmem
  have hT : 0 < T := by exact_mod_cast lt_of_lt_of_le hmem.1 hmem.2
  change Tendsto (fun n => f (itoSourceDyadicSampleTime T n r)) atTop
    (𝓝 (f (itoSourceScaledTime T (itoSourceTimeChart T r)))) at hr
  rwa [itoSourceScaledTime_chart_inverse hT hmem] at hr

/-- No continuity of the path at its jump times is assumed. Null exceptional
times are derived from càdlàg compactness, not input as a convergence premise. -/
theorem itoSource_cadlag_finite_horizon_dyadic_L2
    (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    Tendsto (fun n => eLpNorm (fun r : ℝ =>
      f (itoSourceDyadicSampleTime T n r) - f (Real.toNNReal r)) 2
        ((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ)))) atTop (𝓝 0) := by
  let g : ProSto.Basics.StableLevyJ1Time → ℝ := f ∘ itoSourceScaledTime T
  have hmg : Measurable g := (itoSource_cadlag_measurable f hf).comp
    (itoSourceScaledTime_continuous T).measurable
  have hlim := itoSource_cadlag_unit_dyadic_L2 (itoSourceChartTimeMeasure T)
    g (itoSource_cadlag_scaled_time f hf T) hmg
  have he (n : ℕ) : eLpNorm ((g ∘ itoSourceUnitDyadicLower n)-g) 2
      (itoSourceChartTimeMeasure T) = eLpNorm (fun r : ℝ =>
        f (itoSourceDyadicSampleTime T n r)-f (Real.toNNReal r)) 2
          ((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))) := by
    rw [itoSourceChartTimeMeasure, eLpNorm_map_measure
      ((hmg.comp (itoSourceUnitDyadicLower_measurable n)).sub hmg).aestronglyMeasurable
      (itoSourceTimeChart_continuous T).measurable.aemeasurable]
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hT : 0 < T := by exact_mod_cast lt_of_lt_of_le hr.1 hr.2
    change f (itoSourceDyadicSampleTime T n r) -
      f (itoSourceScaledTime T (itoSourceTimeChart T r)) = _
    rw [itoSourceScaledTime_chart_inverse hT hr]
  simpa only [he] using hlim

end
end ProSto.Brownian
