import ProSto.Brownian.ItoSourceFiniteHorizonLeftSampling
import ProSto.Brownian.SourceBrownianProgressiveRepresentative

/-! Any actual convergent past sampling recovers a càdlàg path at almost
every physical time. This extends the finite-horizon left-sampling result
to the global past dyadic clock used by progressive representatives. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
open ProSto.Basics
noncomputable section

lemma itoSourceScaledTime_chart_inverse_Icc {T : ℝ≥0} (hT : 0 < T)
    {s : ℝ≥0} (hs : s ≤ T) :
    itoSourceScaledTime T (itoSourceTimeChart T (s : ℝ))=s := by
  by_cases hz : s=0
  · subst s
    have he : itoSourceTimeChart T 0=0 := by
      apply Subtype.ext
      simp [itoSourceTimeChart]
    rw [NNReal.coe_zero,he]
    apply NNReal.eq
    change (T : ℝ)*0=0
    ring
  · have hh := itoSourceScaledTime_chart_inverse hT
      (show (s : ℝ) ∈ Ioc (0 : ℝ) (T : ℝ) from ⟨by exact_mod_cast (pos_iff_ne_zero.mpr hz : (0 : ℝ≥0) < s),hs⟩)
    simpa only [Real.toNNReal_coe] using hh

lemma itoSourceTimeChart_scaled_inverse {T : ℝ≥0} (hT : 0 < T) (u : StableLevyJ1Time) :
    itoSourceTimeChart T (itoSourceScaledTime T u : ℝ)=u := by
  apply (itoSourceScaledTime_strictMono hT).injective
  apply itoSourceScaledTime_chart_inverse_Icc hT
  change T*⟨u.val,u.prop.1⟩ ≤ T
  exact mul_le_of_le_one_right (by positivity) (show (⟨u.val,u.prop.1⟩ : ℝ≥0) ≤ 1 from u.prop.2)

lemma itoSource_cadlag_past_sampling_time_ae
    (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0)
    (a : ℕ → ℝ≥0 → ℝ≥0) (ha : ∀ n t, a n t ≤ t)
    (hlim : ∀ t, Tendsto (fun n => a n t) atTop (𝓝 t)) :
    ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))),
      Tendsto (fun n => f (a n (Real.toNNReal r))) atTop (𝓝 (f (Real.toNNReal r))) := by
  by_cases hT : T=0
  · subst T
    simp
  have hTpos := pos_iff_ne_zero.mpr hT
  let b (n : ℕ) (u : StableLevyJ1Time) := itoSourceTimeChart T (a n (itoSourceScaledTime T u) : ℝ)
  have hscaled (u : StableLevyJ1Time) : itoSourceScaledTime T u ≤ T := by
    change T*⟨u.val,u.prop.1⟩ ≤ T
    exact mul_le_of_le_one_right (by positivity) (show (⟨u.val,u.prop.1⟩ : ℝ≥0) ≤ 1 from u.prop.2)
  have hbval (n : ℕ) (u : StableLevyJ1Time) :
      itoSourceScaledTime T (b n u)=a n (itoSourceScaledTime T u) :=
    itoSourceScaledTime_chart_inverse_Icc hTpos ((ha n _).trans (hscaled u))
  have hb (n : ℕ) (u : StableLevyJ1Time) : b n u ≤ u := by
    apply (itoSourceScaledTime_strictMono hTpos).le_iff_le.mp
    rw [hbval]
    exact ha n _
  have hblim (u : StableLevyJ1Time) : Tendsto (fun n => b n u) atTop (𝓝 u) := by
    have hh := (itoSourceTimeChart_continuous T).continuousAt.tendsto.comp
      (NNReal.continuous_coe.continuousAt.tendsto.comp (hlim (itoSourceScaledTime T u)))
    simpa only [b,Function.comp_def,itoSourceTimeChart_scaled_inverse hTpos] using hh
  have hu := itoSource_cadlag_left_sampling_time_ae (itoSourceChartTimeMeasure T)
    (f ∘ itoSourceScaledTime T) (itoSource_cadlag_scaled_time f hf T) b hb hblim
  have hv := ae_of_ae_map (itoSourceTimeChart_continuous T).measurable.aemeasurable hu
  filter_upwards [hv,ae_restrict_mem measurableSet_Ioc] with r hr hmem
  simp only [Function.comp_apply,hbval] at hr
  rwa [itoSourceScaledTime_chart_inverse hTpos hmem] at hr

lemma itoSource_cadlag_global_past_dyadic_time_ae
    (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))),
      Tendsto (fun n => f (brownianDyadicLower n (Real.toNNReal r))) atTop
        (𝓝 (f (Real.toNNReal r))) :=
  itoSource_cadlag_past_sampling_time_ae f hf T brownianDyadicLower brownianDyadicLower_le
    brownianDyadicLower_tendsto

end
end ProSto.Brownian
