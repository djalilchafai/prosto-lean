import ProSto.Brownian.ItoSourceExpectedEnergy
import ProSto.Basics.StableLevyJ1PathSpace
import Mathlib.Topology.Order.ProjIcc

/-! A genuine finite-horizon time chart onto the compact unit interval.
The transported time measure is derived from restricted Lebesgue measure;
its finiteness and null singletons are proved, including the zero horizon.
No time-density or change-of-variable contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
open ProSto.Basics
noncomputable section

def itoSourceTimeChart (T : ℝ≥0) (r : ℝ) : StableLevyJ1Time :=
  Set.projIcc 0 1 (by norm_num) (r / (T : ℝ))

lemma itoSourceTimeChart_continuous (T : ℝ≥0) : Continuous (itoSourceTimeChart T) :=
  continuous_projIcc.comp (continuous_id.div_const _)

lemma itoSourceTimeChart_coe {T : ℝ≥0} (hT : 0 < T) {r : ℝ} (hr : r ∈ Ioc 0 (T : ℝ)) :
    (itoSourceTimeChart T r : ℝ) = r / (T : ℝ) := by
  have hmem : r / (T : ℝ) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg hr.1.le T.coe_nonneg, ?_⟩
    exact (div_le_iff₀ (show (0 : ℝ) < T from hT)).mpr (by simpa using hr.2)
  exact congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) hmem)

def itoSourceChartTimeMeasure (T : ℝ≥0) : Measure StableLevyJ1Time :=
  ((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))).map (itoSourceTimeChart T)

instance itoSourceChartTimeMeasure_finite (T : ℝ≥0) : IsFiniteMeasure (itoSourceChartTimeMeasure T) := by
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))) :=
    ⟨by simp only [Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
  unfold itoSourceChartTimeMeasure
  infer_instance

lemma itoSourceChartTimeMeasure_zero : itoSourceChartTimeMeasure 0 = 0 := by
  simp [itoSourceChartTimeMeasure]

instance itoSourceChartTimeMeasure_nullSingleton (T : ℝ≥0) : NullSingletonClass (itoSourceChartTimeMeasure T) := by
  constructor
  intro t
  by_cases hT : T = 0
  · subst T
    rw [itoSourceChartTimeMeasure_zero]
    simp
  · have hTpos : 0 < T := pos_iff_ne_zero.mpr hT
    rw [itoSourceChartTimeMeasure, Measure.map_apply (itoSourceTimeChart_continuous T).measurable
      (measurableSet_singleton t), Measure.restrict_apply
        ((measurableSet_singleton t).preimage (itoSourceTimeChart_continuous T).measurable)]
    apply measure_mono_null (t := {(T : ℝ) * (t : ℝ)})
    · intro r hr
      have he : (itoSourceTimeChart T r : ℝ) = (t : ℝ) := congrArg Subtype.val hr.1
      rw [itoSourceTimeChart_coe hTpos hr.2] at he
      have hrt : r = (t : ℝ) * (T : ℝ) := (div_eq_iff (show (T : ℝ) ≠ 0 from by exact_mod_cast hT)).mp he
      exact Set.mem_singleton_iff.mpr (hrt.trans (mul_comm _ _))
    · exact measure_singleton _

/-- Actual integral transport under the constructed finite time chart. -/
lemma itoSourceChartTimeMeasure_integral (T : ℝ≥0) (f : StableLevyJ1Time → ℝ) (hf : Measurable f) :
    (∫ t, f t ∂itoSourceChartTimeMeasure T) =
      ∫ r in Ioc 0 (T : ℝ), f (itoSourceTimeChart T r) :=
  integral_map (itoSourceTimeChart_continuous T).measurable.aemeasurable hf.aestronglyMeasurable

def itoSourceScaledTime (T : ℝ≥0) (t : StableLevyJ1Time) : ℝ≥0 :=
  T * ⟨t.val,t.property.1⟩

lemma itoSourceScaledTime_continuous (T : ℝ≥0) : Continuous (itoSourceScaledTime T) := by
  unfold itoSourceScaledTime
  fun_prop

lemma itoSourceScaledTime_strictMono {T : ℝ≥0} (hT : 0 < T) : StrictMono (itoSourceScaledTime T) := by
  intro s t hst
  exact mul_lt_mul_of_pos_left (show (⟨s.val,s.property.1⟩ : ℝ≥0) < ⟨t.val,t.property.1⟩ from hst) hT

lemma itoSourceScaledTime_chart_inverse {T : ℝ≥0} (hT : 0 < T) {r : ℝ} (hr : r ∈ Ioc 0 (T : ℝ)) :
    itoSourceScaledTime T (itoSourceTimeChart T r) = Real.toNNReal r := by
  apply NNReal.eq
  change (T : ℝ) * (itoSourceTimeChart T r : ℝ) = (Real.toNNReal r : ℝ)
  rw [itoSourceTimeChart_coe hT hr, Real.coe_toNNReal r hr.1.le]
  field_simp

lemma itoSource_cadlag_scaled_time (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    IsCadlag (f ∘ itoSourceScaledTime T) := by
  by_cases hT : T = 0
  · subst T
    have he : f ∘ itoSourceScaledTime 0 = (fun _ : StableLevyJ1Time => f 0) := by
      funext t
      change f (itoSourceScaledTime 0 t) = f 0
      congr 1
      apply NNReal.eq
      change (0 : ℝ) * (t : ℝ) = 0
      ring
    rw [he]
    exact continuous_const.isCadlag
  · have hs := itoSourceScaledTime_strictMono (pos_iff_ne_zero.mpr hT)
    have he := itoSourceScaledTime_continuous T
    have hr (t : StableLevyJ1Time) : Tendsto (itoSourceScaledTime T) (𝓝[Ioi t] t)
        (𝓝[Ioi (itoSourceScaledTime T t)] (itoSourceScaledTime T t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨he.continuousWithinAt.tendsto,
        by filter_upwards [self_mem_nhdsWithin] with s hst; exact hs hst⟩
    have hl (t : StableLevyJ1Time) : Tendsto (itoSourceScaledTime T) (𝓝[Iio t] t)
        (𝓝[Iio (itoSourceScaledTime T t)] (itoSourceScaledTime T t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨he.continuousWithinAt.tendsto,
        by filter_upwards [self_mem_nhdsWithin] with s hst; exact hs hst⟩
    refine ⟨fun t => Filter.Tendsto.comp (hf.isRightContinuous _) (hr t), ?_⟩
    intro t
    obtain ⟨l,hlim⟩ := hf.tendsto_nhdsLT (itoSourceScaledTime T t)
    exact ⟨l,hlim.comp (hl t)⟩

end
end ProSto.Brownian
