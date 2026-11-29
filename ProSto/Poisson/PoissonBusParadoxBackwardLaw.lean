import ProSto.Poisson.PoissonBusParadoxJointTail
import ProSto.Poisson.PoissonBusParadoxClippedLaw

/-! Identify the actual backward recurrence law from the printed joint tail,
including its saturation threshold and t=0. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonBus_bounds_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, 0 ≤ poissonBusBackward t (fun i => E i ω) ∧
      poissonBusBackward t (fun i => E i ω) ≤ t ∧
        0 < poissonBusForward t (fun i => E i ω) := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
  exact poissonBus_clock_bounds _ t ht hw.1 hw.2

theorem poissonBus_backward_upper_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) (u : ℝ) :
    P {ω | u ≤ poissonBusBackward t (fun i => E i ω)}=
      poissonBusBackwardLaw rate t (Ici u) := by
  have hg := poissonBus_bounds_ae P E rate hr hlaw hind t ht
  rw [poissonBus_backward_law_Ici]
  by_cases hut : u ≤ t
  · rw [if_pos hut]
    by_cases hu : 0 ≤ u
    · rw [poissonBus_exp_Ici rate u hr,if_pos hu]
      have he : {ω | u ≤ poissonBusBackward t (fun i => E i ω)} =ᵐ[P]
          {ω | u ≤ poissonBusBackward t (fun i => E i ω) ∧
            0 < poissonBusForward t (fun i => E i ω)} := by
        filter_upwards [hg] with ω hω
        exact propext ⟨fun h => ⟨h,hω.2.2⟩,And.left⟩
      rw [measure_congr he]
      simpa using poissonBus_joint_tail P E hE rate hr hlaw hind t u 0 hu hut le_rfl
    · rw [poissonBus_exp_Ici rate u hr,if_neg hu]
      have he : {ω | u ≤ poissonBusBackward t (fun i => E i ω)} =ᵐ[P] univ := by
        filter_upwards [hg] with ω hω
        exact propext (iff_true_intro ((le_of_not_ge hu).trans hω.1))
      exact (measure_congr he).trans measure_univ
  · rw [if_neg hut]
    have he : {ω | u ≤ poissonBusBackward t (fun i => E i ω)} =ᵐ[P] ∅ := by
      filter_upwards [hg] with ω hω
      apply propext
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      intro hh
      exact hut (hh.trans hω.2.1)
    exact (measure_congr he).trans measure_empty

theorem poissonBus_backward_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) :
    HasLaw (fun ω => poissonBusBackward t (fun i => E i ω)) (poissonBusBackwardLaw rate t) P := by
  have hm : Measurable (fun ω => poissonBusBackward t (fun i => E i ω)) :=
    (poissonBus_backward_measurable t).comp (measurable_pi_iff.mpr hE)
  refine ⟨hm.aemeasurable,?_⟩
  apply Measure.ext_of_Ici
  intro u
  rw [Measure.map_apply hm measurableSet_Ici]
  exact poissonBus_backward_upper_tail P E hE rate hr hlaw hind t ht u

end ProSto.Poisson
