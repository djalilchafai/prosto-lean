import ProSto.Poisson.PoissonBusParadoxJointLaw
import ProSto.Poisson.ExponentialFiniteExpectation

/-! The source layer-cake calculation of the actual selected interval mean.
No expectation or integrability contract is an input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonBus_tail_integral (rate t : ℝ) (hr : 0 < rate) (ht : 0 ≤ t) :
    (∫ u in Ioc 0 t, Real.exp (-rate*u))=(1-Real.exp (-rate*t))/rate := by
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hr.ne')]
  simp only [integral_exp,mul_zero,Real.exp_zero,smul_eq_mul]
  field_simp
  ring

theorem poissonBus_backward_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω => poissonBusBackward t (fun i => E i ω)) P := by
  apply Integrable.mono' (integrable_const t)
    ((poissonBus_backward_measurable t).comp (measurable_pi_iff.mpr hE)).aestronglyMeasurable
  filter_upwards [poissonBus_bounds_ae P E rate hr hlaw hind t ht] with ω hω
  simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg hω.1] using hω.2.1

theorem poissonBus_backward_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ ω, poissonBusBackward t (fun i => E i ω) ∂P)=(1-Real.exp (-rate*t))/rate := by
  have hi := poissonBus_backward_integrable P E hE rate hr hlaw hind t ht
  have hg := poissonBus_bounds_ae P E rate hr hlaw hind t ht
  rw [hi.integral_eq_integral_Ioc_meas_le (hg.mono fun _ h => h.1) (hg.mono fun _ h => h.2.1)]
  calc
    (∫ u in Ioc 0 t, P.real {ω | u ≤ poissonBusBackward t (fun i => E i ω)}) =
        ∫ u in Ioc 0 t, Real.exp (-rate*u) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      change P.real {ω | u ≤ poissonBusBackward t (fun i => E i ω)}=Real.exp (-rate*u)
      rw [measureReal_def,poissonBus_backward_upper_tail P E hE rate hr hlaw hind t ht u,
        poissonBus_backward_law_Ici,ite_eq_left hu.2,poissonBus_exp_Ici rate u hr,ite_eq_left hu.1.le,
        ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    _ = _ := poissonBus_tail_integral rate t hr ht

theorem poissonBus_forward_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) : Integrable (fun ω => poissonBusForward t (fun i => E i ω)) P :=
  (poissonBus_forward_hasLaw P E hE rate hr hlaw hind t).integrable (integrable_id_expMeasure hr)

theorem poissonBus_forward_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) : (∫ ω, poissonBusForward t (fun i => E i ω) ∂P)=1/rate :=
  (poissonBus_forward_hasLaw P E hE rate hr hlaw hind t).integral_eq.trans (integral_id_expMeasure hr)

theorem poissonBus_length_integrable_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) :
    Integrable (fun ω => poissonBusIntervalLength t (fun i => E i ω)) P ∧
      (∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P)=
        (1-Real.exp (-rate*t))/rate+1/rate := by
  have hU := poissonBus_backward_integrable P E hE rate hr hlaw hind t t.prop
  have hV := poissonBus_forward_integrable P E hE rate hr hlaw hind t
  simp_rw [poissonBus_length_eq_sum]
  exact ⟨hU.add hV,by rw [integral_add hU hV,
    poissonBus_backward_mean P E hE rate hr hlaw hind t t.prop,
    poissonBus_forward_mean P E hE rate hr hlaw hind t]⟩

end ProSto.Poisson
