import ProSto.Poisson.PoissonBusParadoxBackwardLaw
import ProSto.Poisson.PoissonBusParadoxTailExtensionality

/-! The printed factorized tail identifies the actual joint law, including
all negative thresholds, the backward saturation atom, and t=0. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonBus_joint_upper_rectangles
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) (u v : ℝ) :
    P {ω | u ≤ poissonBusBackward t (fun i => E i ω) ∧
      v ≤ poissonBusForward t (fun i => E i ω)} =
      poissonBusBackwardLaw rate t (Ici u)*expMeasure rate (Ici v) := by
  have hg := poissonBus_bounds_ae P E rate hr hlaw hind t t.prop
  have hV := poissonBus_forward_hasLaw P E hE rate hr hlaw hind t
  have hVm : Measurable (fun ω => poissonBusForward t (fun i => E i ω)) :=
    (poissonBus_forward_measurable t).comp (measurable_pi_iff.mpr hE)
  by_cases hut : u ≤ t
  · by_cases hu : 0 ≤ u
    · by_cases hv : 0 ≤ v
      · have hne : ∀ᵐ ω ∂P, poissonBusForward t (fun i => E i ω) ≠ v := by
          apply (hV.ae_iff (p := fun x => x ≠ v) (by fun_prop)).mpr
          rw [ae_iff]
          simpa using poissonBus_exp_singleton rate v
        have he : {ω | u ≤ poissonBusBackward t (fun i => E i ω) ∧
            v ≤ poissonBusForward t (fun i => E i ω)} =ᵐ[P]
            {ω | u ≤ poissonBusBackward t (fun i => E i ω) ∧
              v < poissonBusForward t (fun i => E i ω)} := by
          filter_upwards [hne] with ω hω
          apply propext
          constructor
          · rintro ⟨hU,hV⟩
            exact ⟨hU,lt_of_le_of_ne hV hω.symm⟩
          · rintro ⟨hU,hV⟩
            exact ⟨hU,hV.le⟩
        rw [measure_congr he,poissonBus_joint_tail P E hE rate hr hlaw hind t u v hu hut hv,
          poissonBus_backward_law_Ici,if_pos hut,poissonBus_exp_Ici rate u hr,if_pos hu,
          poissonBus_exp_Ici rate v hr,if_pos hv,
          ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
        congr 2
        ring
      · rw [poissonBus_exp_Ici rate v hr,if_neg hv,mul_one]
        have he : {ω | u ≤ poissonBusBackward t (fun i => E i ω) ∧
            v ≤ poissonBusForward t (fun i => E i ω)} =ᵐ[P]
            {ω | u ≤ poissonBusBackward t (fun i => E i ω)} := by
          filter_upwards [hg] with ω hω
          exact propext ⟨And.left,fun hh => ⟨hh,(le_of_not_ge hv).trans hω.2.2.le⟩⟩
        rw [measure_congr he]
        exact poissonBus_backward_upper_tail P E hE rate hr hlaw hind t t.prop u
    · rw [poissonBus_backward_law_Ici,if_pos hut,poissonBus_exp_Ici rate u hr,if_neg hu,one_mul]
      have he : {ω | u ≤ poissonBusBackward t (fun i => E i ω) ∧
          v ≤ poissonBusForward t (fun i => E i ω)} =ᵐ[P]
          {ω | v ≤ poissonBusForward t (fun i => E i ω)} := by
        filter_upwards [hg] with ω hω
        exact propext ⟨And.right,fun hh => ⟨(le_of_not_ge hu).trans hω.1,hh⟩⟩
      rw [measure_congr he,← hV.map_eq,Measure.map_apply hVm measurableSet_Ici]
      rfl
  · rw [poissonBus_backward_law_Ici,if_neg hut,zero_mul]
    have he : {ω | u ≤ poissonBusBackward t (fun i => E i ω) ∧
        v ≤ poissonBusForward t (fun i => E i ω)} =ᵐ[P] ∅ := by
      filter_upwards [hg] with ω hω
      apply propext
      simp only [mem_empty_iff_false,iff_false]
      intro hh
      exact hut (hh.1.trans hω.2.1)
    exact (measure_congr he).trans measure_empty

theorem poissonBus_joint_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) :
    HasLaw (fun ω => (poissonBusBackward t (fun i => E i ω),poissonBusForward t (fun i => E i ω)))
      ((poissonBusBackwardLaw rate t).prod (expMeasure rate)) P := by
  letI := poissonBus_backward_law_probability rate t hr
  letI := isProbabilityMeasure_expMeasure hr
  have hm : Measurable (fun ω =>
      (poissonBusBackward t (fun i => E i ω),poissonBusForward t (fun i => E i ω))) :=
    ((poissonBus_backward_measurable t).comp (measurable_pi_iff.mpr hE)).prodMk
      ((poissonBus_forward_measurable t).comp (measurable_pi_iff.mpr hE))
  refine ⟨hm.aemeasurable,?_⟩
  apply poissonBus_measure_eq_of_upper_rectangles
  intro u v
  rw [Measure.map_apply hm (measurableSet_Ici.prod measurableSet_Ici),Measure.prod_prod]
  exact poissonBus_joint_upper_rectangles P E hE rate hr hlaw hind t u v

theorem poissonBus_backward_forward_independent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) :
    IndepFun (fun ω => poissonBusBackward t (fun i => E i ω))
      (fun ω => poissonBusForward t (fun i => E i ω)) P :=
  (indepFun_iff_hasLaw_prodMk_prod (poissonBus_backward_hasLaw P E hE rate hr hlaw hind t t.prop)
    (poissonBus_forward_hasLaw P E hE rate hr hlaw hind t)).mpr
      (poissonBus_joint_hasLaw P E hE rate hr hlaw hind t)

end ProSto.Poisson
