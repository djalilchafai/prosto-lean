import ProSto.Poisson.PoissonBusParadoxJointLaw
import ProSto.Poisson.PoissonBusParadoxTiltedAge

/-! Actual selected-interval tails and the strict positive-time exclusion
of every exponential law. The t=0 exception is handled separately. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonBus_product_sum_tail (rate t s : ℝ) (hr : 0 < rate)
    (ht : 0 ≤ t) (hts : t ≤ s) :
    ((poissonBusBackwardLaw rate t).prod (expMeasure rate))
      {z : ℝ × ℝ | s < z.1+z.2} =
        ENNReal.ofReal ((1+rate*t)*Real.exp (-rate*s)) := by
  letI := poissonBus_backward_law_probability rate t hr
  letI := isProbabilityMeasure_expMeasure hr
  have hset : MeasurableSet {z : ℝ × ℝ | s < z.1+z.2} :=
    measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
  rw [Measure.prod_apply hset]
  have hsection (u : ℝ) : Prod.mk u ⁻¹' {z : ℝ × ℝ | s < z.1+z.2}=Ioi (s-u) := by
    ext v
    change (s < u+v) ↔ s-u < v
    constructor <;> intro h <;> linarith
  simp_rw [hsection]
  have hb : ∀ᵐ u ∂poissonBusBackwardLaw rate t, u ≤ t := by
    change ∀ᵐ u ∂(expMeasure rate).map (fun x => min x t), u ≤ t
    have hm : Measurable (fun x : ℝ => min x t) := measurable_id.min measurable_const
    apply (ae_map_iff hm.aemeasurable measurableSet_Iic).mpr
    exact Eventually.of_forall (fun x => min_le_right x t)
  have he : (fun u : ℝ => expMeasure rate (Ioi (s-u))) =ᵐ[poissonBusBackwardLaw rate t]
      (fun u => ENNReal.ofReal (Real.exp (-rate*s))*ENNReal.ofReal (Real.exp (rate*u))) := by
    filter_upwards [hb] with u hu
    rw [ExponentialMemorylessnessForward.expMeasure_tail hr (by linarith),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    ring
  rw [lintegral_congr_ae he,lintegral_const_mul _ (by fun_prop),
    poissonBus_clipped_exponential_moment rate t hr ht,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  ring

theorem poissonBus_length_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) (s : ℝ) (hts : (t:ℝ) ≤ s) :
    P {ω | s < poissonBusIntervalLength t (fun i => E i ω)}=
      ENNReal.ofReal ((1+rate*t)*Real.exp (-rate*s)) := by
  have hj := poissonBus_joint_hasLaw P E hE rate hr hlaw hind t
  have hset : MeasurableSet {z : ℝ × ℝ | s < z.1+z.2} :=
    measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
  have he : P {ω | s < poissonBusIntervalLength t (fun i => E i ω)}=
      ((poissonBusBackwardLaw rate t).prod (expMeasure rate)) {z : ℝ × ℝ | s < z.1+z.2} := by
    rw [← hj.map_eq,Measure.map_apply_of_aemeasurable hj.aemeasurable hset]
    congr 1
    ext ω
    simp [poissonBus_length_eq_sum]
  rw [he]
  exact poissonBus_product_sum_tail rate t s hr t.prop hts

theorem poissonBus_positive_time_not_exponential
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) (ht : 0 < t) (q : ℝ) (hq : 0 < q) :
    ¬HasLaw (fun ω => poissonBusIntervalLength t (fun i => E i ω)) (expMeasure q) P := by
  intro htarget
  have htR : 0 < (t:ℝ) := ht
  have hC : 0 < 1+rate*t := by positivity
  have hexp (s : ℝ) (hs : 0 ≤ s) :
      P {ω | s < poissonBusIntervalLength t (fun i => E i ω)}=
        ENNReal.ofReal (Real.exp (-q*s)) := by
    calc
      _ = expMeasure q (Ioi s) := by
        rw [← htarget.map_eq,Measure.map_apply_of_aemeasurable htarget.aemeasurable measurableSet_Ioi]
        rfl
      _ = _ := by simpa only [neg_mul] using ExponentialMemorylessnessForward.expMeasure_tail hq hs
  have hone : Real.exp (-q*t)=(1+rate*t)*Real.exp (-rate*t) := by
    have he := (hexp t t.prop).symm.trans (poissonBus_length_tail P E hE rate hr hlaw hind t t le_rfl)
    exact (ENNReal.ofReal_eq_ofReal_iff (Real.exp_nonneg _) (mul_nonneg hC.le (Real.exp_nonneg _))).mp he
  have htwo : Real.exp (-q*(2*t))=(1+rate*t)*Real.exp (-rate*(2*t)) := by
    have he := (hexp (2*t) (by positivity)).symm.trans
      (poissonBus_length_tail P E hE rate hr hlaw hind t (2*t) (by linarith))
    exact (ENNReal.ofReal_eq_ofReal_iff (Real.exp_nonneg _) (mul_nonneg hC.le (Real.exp_nonneg _))).mp he
  have hdouble (a : ℝ) : Real.exp (-a*(2*t))=Real.exp (-a*t)^2 := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  rw [hdouble,hdouble,hone] at htwo
  have hz : (1+rate*t)*(rate*t)*Real.exp (-rate*t)^2=0 := by nlinarith [htwo]
  have hp : 0 < (1+rate*t)*(rate*t)*Real.exp (-rate*t)^2 :=
    mul_pos (mul_pos hC (mul_pos hr htR)) (sq_pos_of_pos (Real.exp_pos _))
  linarith

end ProSto.Poisson
