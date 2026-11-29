import ProSto.Poisson.InsurancePoissonRuinDriftPremium
import ProSto.Poisson.InsurancePoissonRuinDriftCertain
import ProSto.Poisson.InsurancePoissonRuinDriftIncrements
import ProSto.Poisson.InsurancePoissonRuinDriftLILConsequence
import ProSto.Poisson.InsurancePoissonRuinDriftUnboundedTransfer
import ProSto.Basics.IidRealLILOriginalSpace

/-! Original exam133–137: all three insurance premium regimes. The critical
case derives the actual centered finite-variance iid LIL from the original
model, then actual walk unboundedness and actual finite ruin. There is no LIL,
oscillation, embedding or desired-ruin contract among the endpoint premises.
This application remains isolated until all proof prerequisites and this file
receive independent acceptance. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Poisson

theorem insurancePoissonRuinDrift_critical_certain
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (hp : premium = mean * rate) :
    P {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤} = 1 := by
  let Z := insuranceRuinDriftIncrement E X premium
  let v := Var[Z 0;P]
  have hv : 0 < v := h.increment_variance_pos
  have hLIL := ProSto.Basics.iidRealLIL_original_space P Z h.increment_measurable
    h.increment_independent h.increment_identical (h.increment_memLp_two 0)
    (h.critical_increment_centered hp) hv
  have hwalk : ∀ᵐ ω ∂P, ∀ c : ℝ, ∃ n : ℕ,
      c < insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) premium n := by
    filter_upwards [hLIL] with ω hω
    have hlim : limsup (fun n =>
        ((insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) premium n /
          insuranceRuinDriftLILScale v n : ℝ) : EReal)) atTop = 1 := by
      simpa only [Z, v, insuranceRuinDriftLILScale, insuranceRuinDrift_increment_sum_eq_walk] using hω.2
    exact insuranceRuinDrift_walk_unbounded_from_LIL _ v hv hlim
  exact insuranceRuinDrift_probability_one_of_walk_unbounded P E X rate h.rate_pos
    h.wait_law h.wait_independent premium h.premium_pos hwalk capital

theorem insurancePoissonRuinDrift_full_source
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    (premium < mean * rate →
      P {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤} = 1) ∧
    (mean * rate < premium →
      P {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤} < 1) ∧
    (premium = mean * rate →
      P {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤} = 1) :=
  ⟨insurancePoissonRuinDrift_below_mean_certain h,
    insurancePoissonRuinDrift_above_mean_not_certain h,
    insurancePoissonRuinDrift_critical_certain h⟩

end ProSto.Poisson
