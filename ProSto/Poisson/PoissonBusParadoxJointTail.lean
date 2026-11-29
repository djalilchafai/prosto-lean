import ProSto.Poisson.PoissonBusParadoxClock
import ProSto.Poisson.PpsCharacterizationCountingIncrementLaw
import ProSto.Poisson.ExponentialLawFromSurvival
import ProSto.Poisson.ExponentialMemorylessnessForward

/-! The printed no-jump event and Poisson increment calculation, followed
by forward-law identification from these tails. All variables stay on the
original Ω; no forward residual-law contract is used. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonBus_joint_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t u v : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) (hv : 0 ≤ v) :
    P {ω | u ≤ poissonBusBackward t (fun i => E i ω) ∧
      v < poissonBusForward t (fun i => E i ω)} =
        ENNReal.ofReal (Real.exp (-rate*(u+v))) := by
  have he : {ω | u ≤ poissonBusBackward t (fun i => E i ω) ∧
      v < poissonBusForward t (fun i => E i ω)} =ᵐ[P]
      {ω | sourcePoissonCount (fun i => E i ω) (t+v)-
        sourcePoissonCount (fun i => E i ω) (t-u)=0} := by
    filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
    exact propext (poissonBus_joint_event _ t u v hu hut hv hw.1 hw.2)
  let s : ℝ≥0 := ⟨t-u,by linarith⟩
  let q : ℝ≥0 := ⟨t+v,by linarith⟩
  have hs : s ≤ q := by change t-u ≤ t+v; linarith
  have hi := pps_counting_increment_poisson_law P E hE rate hr hlaw hind s q hs
  have hm : P {ω | sourcePoissonCount (fun i => E i ω) (t+v)-
        sourcePoissonCount (fun i => E i ω) (t-u)=0} =
      poissonMeasure (Real.toNNReal (rate*((q:ℝ)-(s:ℝ)))) {0} := by
    rw [← hi.map_eq,Measure.map_apply_of_aemeasurable hi.aemeasurable (measurableSet_singleton 0)]
    rfl
  rw [measure_congr he,hm,poissonMeasure_singleton]
  have hc : 0 ≤ rate*((q:ℝ)-(s:ℝ)) := mul_nonneg hr.le (sub_nonneg.mpr hs)
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one,
    Real.coe_toNNReal _ hc]
  congr 2
  change -(rate*((t+v)-(t-u))) = -rate*(u+v)
  ring

theorem poissonBus_forward_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) :
    HasLaw (fun ω => poissonBusForward t (fun i => E i ω)) (expMeasure rate) P := by
  have hm : Measurable (fun ω => poissonBusForward t (fun i => E i ω)) :=
    (poissonBus_forward_measurable t).comp (measurable_pi_iff.mpr hE)
  refine ⟨hm.aemeasurable,?_⟩
  refine ExponentialLawFromSurvival.eq_expMeasure_of_survival_tails
    (P.map (fun ω => poissonBusForward t (fun i => E i ω))) ?_ rate hr ?_
  · rw [Measure.map_apply hm measurableSet_Iio,measure_eq_zero_iff_ae_notMem]
    filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
    exact not_lt.mpr (poissonBus_clock_bounds _ t t.prop hw.1 hw.2).2.2.le
  · intro v hv
    rw [Measure.map_apply hm measurableSet_Ioi]
    change P {ω | v < poissonBusForward t (fun i => E i ω)}=expMeasure rate (Ioi v)
    have he : {ω | v < poissonBusForward t (fun i => E i ω)} =ᵐ[P]
        {ω | 0 ≤ poissonBusBackward t (fun i => E i ω) ∧
          v < poissonBusForward t (fun i => E i ω)} := by
      filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
      have hU := (poissonBus_clock_bounds _ t t.prop hw.1 hw.2).1
      exact propext ⟨fun h => ⟨hU,h⟩,And.right⟩
    rw [measure_congr he,poissonBus_joint_tail P E hE rate hr hlaw hind t 0 v le_rfl t.prop hv,
      ExponentialMemorylessnessForward.expMeasure_tail hr hv]
    simp [neg_mul]

end ProSto.Poisson
