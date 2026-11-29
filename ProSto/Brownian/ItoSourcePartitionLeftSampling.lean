import ProSto.Brownian.ItoSourceDeterministicPartition
import ProSto.Brownian.ItoSourceCadlagLeftSampling
import ProSto.Brownian.ItoSourceFiniteTimeChart

/-! Mesh-to-zero left sampling for actual deterministic partitions.
The càdlàg jump exception is derived; continuity of the integrand is not
assumed. Raw finite step representatives retain their endpoint convention. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section
namespace SourceItoDeterministicPartition
variable {T : ℝ≥0}

lemma leftTime_tendsto (π : ℕ → SourceItoDeterministicPartition T)
    (hmesh : Tendsto (fun n => (π n).mesh) atTop (𝓝 0)) (t : ℝ≥0) (ht : t < T) :
    Tendsto (fun n => (π n).leftTime t) atTop (𝓝 t) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm : Tendsto (fun n => ((π n).mesh : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.mpr hmesh
  filter_upwards [(tendsto_order.mp hm).2 ε hε] with n hn
  have hle := (π n).leftTime_le t ht
  have hgap := (π n).leftTime_error_le_mesh t ht
  have hreal : (t : ℝ)-((π n).leftTime t : ℝ) ≤ ((π n).mesh : ℝ) := by
    simpa only [NNReal.coe_sub hle] using (show (((t-(π n).leftTime t : ℝ≥0) : ℝ)) ≤ ((π n).mesh : ℝ) by exact_mod_cast hgap)
  have hd : dist ((π n).leftTime t) t ≤ ((π n).mesh : ℝ) := by
    change dist (((π n).leftTime t : ℝ≥0) : ℝ) (t : ℝ) ≤ _
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
    exact hreal
  exact hd.trans_lt hn

lemma real_cell_unique (π : SourceItoDeterministicPartition T) {i j : ℕ} {r : ℝ}
    (hi : r ∈ Ico (π.time i : ℝ) (π.time (i+1) : ℝ))
    (hj : r ∈ Ico (π.time j : ℝ) (π.time (j+1) : ℝ)) : i=j := by
  apply le_antisymm
  · by_contra hn
    have hji : j+1 ≤ i := by omega
    have he : (π.time (j+1) : ℝ) ≤ (π.time i : ℝ) := by exact_mod_cast π.monotone hji
    exact (not_lt_of_ge (he.trans hi.1)) hj.2
  · by_contra hn
    have hij : i+1 ≤ j := by omega
    have he : (π.time (i+1) : ℝ) ≤ (π.time j : ℝ) := by exact_mod_cast π.monotone hij
    exact (not_lt_of_ge (he.trans hj.1)) hi.2

lemma stepIntegrand_eq_on_cell {Ω : Type*} (π : SourceItoDeterministicPartition T)
    (H : ℝ≥0 → Ω → ℝ) {i : ℕ} (hi : i < π.intervals) {r : ℝ}
    (hr : r ∈ Ico (π.time i : ℝ) (π.time (i+1) : ℝ)) (ω : Ω) :
    π.stepIntegrand H r ω=H (π.time i) ω := by
  unfold stepIntegrand itoSourceElementaryCadlagIntegrand
  rw [Finset.sum_eq_single i]
  · exact ite_eq_left hr
  · intro j hj hji
    have hn : r ∉ Ico (π.time j : ℝ) (π.time (j+1) : ℝ) := fun hh => hji (π.real_cell_unique hh hr)
    exact ite_eq_right hn
  · intro hn
    exact (hn (Finset.mem_range.mpr hi)).elim

lemma stepIntegrand_value {Ω : Type*} (π : SourceItoDeterministicPartition T)
    (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ht : t < T) (ω : Ω) :
    π.stepIntegrand H (t : ℝ) ω=H (π.leftTime t) ω := by
  apply π.stepIntegrand_eq_on_cell H (π.cellIndex_spec t ht).1
  exact ⟨by exact_mod_cast (π.cellIndex_spec t ht).2.1,
    by exact_mod_cast (π.cellIndex_spec t ht).2.2⟩

lemma stepIntegrand_abs_le {Ω : Type*} (π : SourceItoDeterministicPartition T)
    (H : ℝ≥0 → Ω → ℝ) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ t ω, |H t ω| ≤ C)
    (r : ℝ) (ω : Ω) : |π.stepIntegrand H r ω| ≤ C := by
  by_cases he : ∃ i < π.intervals, r ∈ Ico (π.time i : ℝ) (π.time (i+1) : ℝ)
  · obtain ⟨i,hi,hr⟩ := he
    rw [π.stepIntegrand_eq_on_cell H hi hr ω]
    exact hb _ _
  · have hz : π.stepIntegrand H r ω=0 := by
      unfold stepIntegrand itoSourceElementaryCadlagIntegrand
      apply Finset.sum_eq_zero
      intro i hi
      exact ite_eq_right (fun hr => he ⟨i,Finset.mem_range.mp hi,hr⟩)
    rw [hz,abs_zero]
    exact hC

lemma stepIntegrand_measurable {Ω : Type*} [MeasurableSpace Ω] (π : SourceItoDeterministicPartition T)
    (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable (H t)) :
    Measurable (fun p : ℝ × Ω => π.stepIntegrand H p.1 p.2) := by
  unfold stepIntegrand itoSourceElementaryCadlagIntegrand
  apply Finset.measurable_sum
  intro i hi
  exact ((hH (π.time i)).comp measurable_snd).ite
    (measurable_fst measurableSet_Ico) measurable_const

private lemma chart_coe_closed {T : ℝ≥0} (hT : 0 < T) {r : ℝ} (hr : r ∈ Icc 0 (T : ℝ)) :
    (itoSourceTimeChart T r : ℝ)=r/(T : ℝ) := by
  have hm : r/(T : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr.1 T.coe_nonneg,
    (div_le_iff₀ (show (0 : ℝ) < T from hT)).mpr (by simpa using hr.2)⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) hm)

private lemma scaled_chart_inverse_closed {T : ℝ≥0} (hT : 0 < T) (t : ℝ≥0) (ht : t ≤ T) :
    itoSourceScaledTime T (itoSourceTimeChart T (t : ℝ))=t := by
  apply NNReal.eq
  change (T : ℝ)*(itoSourceTimeChart T (t : ℝ) : ℝ)=(t : ℝ)
  rw [chart_coe_closed hT ⟨t.coe_nonneg,by exact_mod_cast ht⟩]
  field_simp

lemma cadlag_step_time_ae (π : ℕ → SourceItoDeterministicPartition T)
    (hmesh : Tendsto (fun n => (π n).mesh) atTop (𝓝 0))
    (f : ℝ≥0 → ℝ) (hf : IsCadlag f) :
    ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))),
      Tendsto (fun n => (π n).stepIntegrand (fun t (_ : Unit) => f t) r ()) atTop
        (𝓝 (f (Real.toNNReal r))) := by
  let g := f ∘ itoSourceScaledTime T
  obtain ⟨S,hS,hprop⟩ := itoSource_cadlag_left_sampling_countable_exception g (itoSource_cadlag_scaled_time f hf T)
  have hu : ∀ᵐ u ∂itoSourceChartTimeMeasure T, u ∉ S := by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_mem_eq] using hS.measure_zero (μ := itoSourceChartTimeMeasure T)
  have hv := ae_of_ae_map (itoSourceTimeChart_continuous T).measurable.aemeasurable hu
  filter_upwards [hv,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (T : ℝ))] with r hnot hr hne
  have hT : 0 < T := by exact_mod_cast lt_of_lt_of_le hr.1 hr.2
  have he : (Real.toNNReal r : ℝ)=r := Real.coe_toNNReal _ hr.1.le
  have ht : Real.toNNReal r < T := by
    exact_mod_cast (show (Real.toNNReal r : ℝ) < (T : ℝ) by rw [he]; exact lt_of_le_of_ne hr.2 hne)
  let a (n : ℕ) := itoSourceTimeChart T ((π n).leftTime (Real.toNNReal r) : ℝ)
  have ha (n : ℕ) : a n ≤ itoSourceTimeChart T r := by
    have hleft := (π n).leftTime_le (Real.toNNReal r) ht
    change (a n : ℝ) ≤ (itoSourceTimeChart T r : ℝ)
    rw [chart_coe_closed hT ⟨((π n).leftTime (Real.toNNReal r)).coe_nonneg,
      by exact_mod_cast hleft.trans ht.le⟩,itoSourceTimeChart_coe hT hr]
    apply div_le_div_of_nonneg_right _ T.coe_nonneg
    have hreal : ((π n).leftTime (Real.toNNReal r) : ℝ) ≤ (Real.toNNReal r : ℝ) := by exact_mod_cast hleft
    simpa only [he] using hreal
  have hlr : Tendsto (fun n => ((π n).leftTime (Real.toNNReal r) : ℝ)) atTop (𝓝 r) := by
    have hh := NNReal.tendsto_coe.mpr (leftTime_tendsto π hmesh (Real.toNNReal r) ht)
    simpa only [he] using hh
  have halim : Tendsto a atTop (𝓝 (itoSourceTimeChart T r)) :=
    (itoSourceTimeChart_continuous T).continuousAt.tendsto.comp hlr
  have hl := hprop (itoSourceTimeChart T r) hnot a ha halim
  have hseq (n : ℕ) : g (a n)=(π n).stepIntegrand (fun t (_ : Unit) => f t) r () := by
    change f (itoSourceScaledTime T (itoSourceTimeChart T ((π n).leftTime (Real.toNNReal r) : ℝ)))=_
    rw [scaled_chart_inverse_closed hT _ ((π n).leftTime_le _ ht |>.trans ht.le)]
    have hv := (π n).stepIntegrand_value (fun t (_ : Unit) => f t) (Real.toNNReal r) ht ()
    rw [he] at hv
    exact hv.symm
  have htarget : g (itoSourceTimeChart T r)=f (Real.toNNReal r) :=
    congrArg f (itoSourceScaledTime_chart_inverse hT hr)
  rw [show (fun n => g (a n))=(fun n => (π n).stepIntegrand (fun t (_ : Unit) => f t) r ()) from funext hseq,
    htarget] at hl
  exact hl

end SourceItoDeterministicPartition
end
end ProSto.Brownian
