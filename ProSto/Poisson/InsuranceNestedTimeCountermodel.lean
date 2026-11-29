import ProSto.Poisson.InsuranceFortuneSignedCounterexample
import ProSto.Poisson.InsuranceCompoundPoissonStrongLaw
import ProSto.Poisson.ExponentialMemorylessnessForward

/-! Source resolution of exam2025:429. The literal term is `Z_(N_(T_n))`,
where the standing source defines `Z` as the time-indexed compound process.
The model below has independent actual iid Exp(1) waits and positive iid
Exp(1) claims, mean1, second moment2, variance1, capital0 and premium1.
The nested-time equality fails on an event of probability at least exp(-1).
No frozen source is changed; the corrected identity is in a separate module. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

/-- Literal nested TIME evaluation in exam429, not the intended claim sum. -/
def insuranceNestedTimeLiteralRhs {Ω : Type*} (E X : ℕ → Ω → ℝ)
    (capital premium : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  capital + premium*(t : ℝ) -
    insuranceCompoundPoissonSum E X (sourcePoissonCount (fun i => E i ω) t : ℝ≥0) ω

namespace InsuranceNestedTimeCountermodel
open InsuranceFortuneSignedCounterexample

/-- The genuine original source model, here with strictly positive claims. -/
theorem original_positive_model : InsurancePoissonRuinDriftModel P E V 1 1 2 0 1 := by
  have hv (i : ℕ) : Measurable (V i) := (measurable_pi_apply i).comp measurable_snd
  have hvi : iIndepFun V P := (iIndepFun_iff_hasLaw_Pi_infinitePi vLaw vArray.aemeasurable).mpr vArray
  have hL2 : MemLp (V 0) 2 P := (vLaw 0).memLp (insuranceRuinDrift_exp_memLp_two (by norm_num))
  have hm : (∫ ω, V 0 ω ∂P) = 1 := by
    simpa using (vLaw 0).integral_eq.trans (integral_id_expMeasure (by norm_num : (0:ℝ)<1))
  have hs : (∫ ω, (V 0 ω)^2 ∂P) = 2 := by
    simpa using ((vLaw 0).integral_comp
      ((by fun_prop : Measurable (fun x : ℝ => x^2)).aestronglyMeasurable)).trans
      (insuranceRuinDrift_exp_second_moment (by norm_num : (0:ℝ)<1))
  have hi : IndepFun (fun ω : Ω => ω.2)
      (fun ω => sourcePoissonPath (fun i => E i ω)) P :=
    (indepFun_prod measurable_sourcePoissonPath measurable_id).symm
  exact ⟨originalModel.wait_measurable,hv,by norm_num,eLaw,originalModel.wait_independent,
    hvi,fun i => (vLaw i).identDistrib (vLaw 0),hL2,hm,hs,by norm_num,hi,
    by norm_num,by norm_num⟩

/-- The first actual arrival time, with a total definition off the valid-clock set. -/
def firstArrival (ω : Ω) : ℝ≥0 := (E 0 ω).toNNReal

theorem firstArrival_is_actual_arrival :
    ∀ᵐ ω ∂P, (firstArrival ω : ℝ) = sourcePoissonArrival (fun i => E i ω) 1 := by
  filter_upwards [sourcePoisson_wait_positive_ae P E 1 (by norm_num) eLaw] with ω hw
  simp [firstArrival,sourcePoissonArrival,Real.toNNReal_of_nonneg (hw 0).le]

theorem firstArrival_actual_count :
    ∀ᵐ ω ∂P, sourcePoissonCount (fun i => E i ω) (firstArrival ω) = 1 := by
  filter_upwards [sourcePoisson_clock_good_ae P E 1 (by norm_num) eLaw
    originalModel.wait_independent, firstArrival_is_actual_arrival] with ω hc ht
  apply (sourcePoissonCount_eq_iff_bracket _ _ (firstArrival ω).prop hc.1 hc.2 1).mpr
  change sourcePoissonArrival (fun i => E i ω) 1 ≤ (firstArrival ω : ℝ) ∧
    (firstArrival ω : ℝ) < sourcePoissonArrival (fun i => E i ω) (1+1)
  rw [ht]
  exact ⟨le_rfl,sourcePoissonArrival_strictMono _ hc.1 (Nat.lt_succ_self 1)⟩

/-- The literal failure event is measurable up to the original measure's null sets. -/
theorem literal_nested_time_failure_nullMeasurable :
    NullMeasurableSet {ω | insuranceRuinFortune (fun i => E i ω) (fun i => V i ω) 0 1
      (firstArrival ω) ≠ insuranceNestedTimeLiteralRhs E V 0 1 (firstArrival ω) ω} P := by
  have hm : MeasurableSet {ω | V 0 ω ≠ insuranceCompoundPoissonSum E V 1 ω} :=
    (measurableSet_eq_fun (original_positive_model.claim_measurable 0)
      (insuranceCompoundPoissonSum_measurable E V original_positive_model.wait_measurable
        original_positive_model.claim_measurable 1)).compl
  apply hm.nullMeasurableSet.congr
  filter_upwards [firstArrival_actual_count] with ω hc
  simp only [insuranceRuinFortune,insuranceNestedTimeLiteralRhs,
    hc,Nat.cast_one,Finset.sum_range_one]
  exact propext (by constructor <;> intro hh he <;> apply hh <;> linarith)

/-- On an explicit positive-probability source event, N_(T₁)=1 but N₁=0. -/
theorem nested_time_failure_on_first_wait :
    ∀ᵐ ω ∂P, 1 < E 0 ω →
      insuranceRuinFortune (fun i => E i ω) (fun i => V i ω) 0 1 (firstArrival ω) ≠
        insuranceNestedTimeLiteralRhs E V 0 1 (firstArrival ω) ω := by
  filter_upwards [sourcePoisson_clock_good_ae P E 1 (by norm_num) eLaw
      originalModel.wait_independent,
    sourcePoisson_wait_positive_ae P V 1 (by norm_num) vLaw] with ω hc hV he
  have ht : (firstArrival ω : ℝ) = E 0 ω := Real.coe_toNNReal _ (hc.1 0).le
  have hT : sourcePoissonCount (fun i => E i ω) (firstArrival ω) = 1 := by
    apply (sourcePoissonCount_eq_iff_bracket _ _ (firstArrival ω).prop hc.1 hc.2 1).mpr
    have ha : sourcePoissonArrival (fun i => E i ω) 1 = E 0 ω := by simp [sourcePoissonArrival]
    have hb : sourcePoissonArrival (fun i => E i ω) (1+1) = E 0 ω + E 1 ω := by
      simp [sourcePoissonArrival, Finset.sum_range_succ]
    rw [ha,hb]
    change E 0 ω ≤ (firstArrival ω : ℝ) ∧ (firstArrival ω : ℝ) < E 0 ω + E 1 ω
    rw [ht]
    exact ⟨le_rfl, lt_add_of_pos_right _ (hc.1 1)⟩
  have h1 : sourcePoissonCount (fun i => E i ω) (1 : ℝ≥0) = 0 := by
    apply (sourcePoissonCount_eq_iff_bracket _ _ (by norm_num) hc.1 hc.2 0).mpr
    simpa [sourcePoissonArrival] using And.intro (by norm_num : (0:ℝ)≤1) he
  have hp : 0 < V 0 ω := hV 0
  simp only [insuranceRuinFortune, insuranceNestedTimeLiteralRhs,
    insuranceCompoundPoissonSum, hT, Nat.cast_one, h1, Finset.sum_range_one,
    Finset.range_zero, Finset.sum_empty, zero_add, one_mul, sub_zero]
  linarith

theorem first_wait_event_probability :
    P {ω | 1 < E 0 ω} = ENNReal.ofReal (Real.exp (-1)) := by
  have hh := congrArg (fun μ : Measure ℝ => μ (Ioi 1)) (eLaw 0).map_eq
  rw [Measure.map_apply (originalModel.wait_measurable 0) measurableSet_Ioi] at hh
  change P {ω | 1 < E 0 ω} = _ at hh
  rw [hh,ExponentialMemorylessnessForward.expMeasure_tail (by norm_num) (by norm_num)]
  norm_num

/-- A quantitative actual-model counterexample to the literal nested-time term. -/
theorem literal_nested_time_failure_probability :
    ENNReal.ofReal (Real.exp (-1)) ≤
      P {ω | insuranceRuinFortune (fun i => E i ω) (fun i => V i ω) 0 1 (firstArrival ω) ≠
        insuranceNestedTimeLiteralRhs E V 0 1 (firstArrival ω) ω} := by
  rw [← first_wait_event_probability]
  exact measure_mono_ae nested_time_failure_on_first_wait

theorem literal_nested_time_equality_not_ae :
    ¬ (∀ᵐ ω ∂P,
      insuranceRuinFortune (fun i => E i ω) (fun i => V i ω) 0 1 (firstArrival ω) =
        insuranceNestedTimeLiteralRhs E V 0 1 (firstArrival ω) ω) := by
  intro hh
  have hz : P {ω | insuranceRuinFortune (fun i => E i ω) (fun i => V i ω) 0 1 (firstArrival ω) ≠
      insuranceNestedTimeLiteralRhs E V 0 1 (firstArrival ω) ω} = 0 := by
    simpa only [ae_iff] using hh
  have hp : 0 < ENNReal.ofReal (Real.exp (-1)) := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  exact hp.not_ge (hz ▸ literal_nested_time_failure_probability)

end InsuranceNestedTimeCountermodel
end ProSto.Poisson
