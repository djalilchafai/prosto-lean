import ProSto.Markov.SourceErgodicWeakerEntrance
import ProSto.Markov.SourceInvariantClassReturnCoordinates

/-! The ratio of visit counts for two states in the same positive recurrent class. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- The invariant law of a positive class exists. For every such law its two
atom masses give the original trajectory's visit ratio and the mean-return ratio. -/
theorem ergodic_positive_class_visit_ratio (S : SourceMarkovProcess Ω E) (C : Set E)
    (hC : C ∈ sourceIrreducibleClasses S.transition)
    (hp : ∀ z ∈ C, chapterPositiveRecurrent S.transition S.transition_row_sum z)
    (hstart : ∀ᵐ ω ∂S.measure, S.trajectory ω 0 ∈ C) (x y : E) (hx : x ∈ C) (hy : y ∈ C) :
    let M := fun z => (canonicalMeanReturnTime S.transition S.transition_row_sum z).toReal
    ∃! μ : Measure E, IsProbabilityMeasure μ ∧ chapterInvariantMeasure S.transition μ ∧ μ Cᶜ = 0 ∧
      0 < (μ {x}).toReal / (μ {y}).toReal ∧
      M y / M x = (μ {x}).toReal / (μ {y}).toReal ∧
      ∀ᵐ ω ∂S.measure,
        (∀ᶠ n in atTop, 0 < singletonVisitCount y (S.trajectory ω) n) ∧
        Tendsto (fun n => (singletonVisitCount x (S.trajectory ω) n : ℝ) /
          singletonVisitCount y (S.trajectory ω) n) atTop (𝓝 (M y / M x)) := by
  intro M
  have hrec : sourceIsRecurrenceClass S.transition S.transition_row_sum C :=
    ⟨hC,fun z hz => (hp z hz).1⟩
  have hc := (source_recurrenceClass_criterion_and_closed S.transition S.transition_row_sum C).2 hrec
  obtain ⟨μ,hμ,hi,hs⟩ := (closed_positive_class_supports_probability _ _ C hC hc).1.mp hp
  have atom (ν : Measure E) (hν : IsProbabilityMeasure ν)
      (hv : chapterInvariantMeasure S.transition ν) (hvs : ν Cᶜ=0) (z : E) (hz : z∈C) :
      (canonicalMeanReturnTime S.transition S.transition_row_sum z)⁻¹ = ν {z} := by
    simpa using (recurrent_class_measure_return_coordinates _ _ C hrec z hz ν hv hvs).2.2.2.2.2
  have coord (z : E) (hz : z∈C) : (M z)⁻¹ = (μ {z}).toReal := by
    simpa [M] using congrArg ENNReal.toReal (atom μ hμ hi hs z hz)
  have mpos (z : E) (hz : z∈C) : 0 < M z :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_canonicalMeanReturnTime _ _ z))) (hp z hz).2.ne
  have hf (z : E) (hz : z∈C) := ergodic_frequency_of_actual_entrance S z (hp z hz).1
  have lim (z : E) (hz : z∈C) : ∀ᵐ ω ∂S.measure, Tendsto
      (fun n => (singletonVisitCount z (S.trajectory ω) n : ℝ) / n) atTop (𝓝 (M z)⁻¹) := by
    have hclass : ∀ᵐ ω ∂S.measure, S.trajectory ω 0 ∈ sourceCommunicationClass S.transition z := by
      obtain ⟨a,ha⟩ := hC
      rw [←ha] at hstart hz
      exact hstart.mono fun ω hw => sourceKernelCommunicates_trans _ (sourceKernelCommunicates_symm _ hz) hw
    simpa [M] using (hf z hz).2 ((hf z hz).1 hclass)
  refine ⟨μ,⟨hμ,hi,hs,?_,?_,?_⟩,?_⟩
  · rw [←coord x hx,←coord y hy]
    positivity [mpos x hx,mpos y hy]
  · rw [←coord x hx,←coord y hy]
    simp [div_eq_mul_inv,mul_comm]
  · filter_upwards [lim x hx,lim y hy] with ω hlx hly
    have pos := hly.eventually (lt_mem_nhds (inv_pos.mpr (mpos y hy)))
    refine ⟨?_,?_⟩
    · filter_upwards [pos] with n hn
      by_contra! hz
      have hzero := Nat.eq_zero_of_le_zero hz
      simp [hzero] at hn
    · have h := hlx.div hly (inv_ne_zero (mpos y hy).ne')
      rw [show (M x)⁻¹/(M y)⁻¹ = M y/M x by simp [div_eq_mul_inv,mul_comm]] at h
      apply h.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp [div_div_div_cancel_right₀ h0]
  · rintro ν ⟨hν,hv,hvs,_⟩
    apply Measure.ext_of_singleton
    intro z
    by_cases hz : z ∈ C
    · exact (atom ν hν hv hvs z hz).symm.trans (atom μ hμ hi hs z hz)
    · rw [measure_mono_null (singleton_subset_iff.mpr hz) hvs,
        measure_mono_null (singleton_subset_iff.mpr hz) hs]

end ProSto.Markov
