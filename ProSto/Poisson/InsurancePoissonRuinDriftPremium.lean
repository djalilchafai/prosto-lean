import ProSto.Poisson.InsurancePoissonRuinDriftCertain
import ProSto.Poisson.InsurancePoissonRuinDriftSafety

/-! Full second drift regime of examen-prosto-2025-2026.tex:134–135.
The actual negative-drift SLLN supplies the finite restart-height bound;
the first-arrival independent restart and exponential tail give a positive
safety probability. The critical LIL clause is not asserted here. -/
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

/-- The original high-premium insurance model has positive survival probability. -/
theorem insurancePoissonRuinDrift_above_mean_survival
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (hp : mean*rate < premium) :
    0 < P {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium = ⊤} := by
  have hb : mean-premium/rate < 0 := by
    have := (lt_div_iff₀ h.rate_pos).mpr hp
    linarith
  have hneg : ∀ᵐ ω ∂P, Tendsto
      (insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) premium) atTop atBot := by
    filter_upwards [h.walk_average] with ω hω
    exact insuranceRuinDrift_walk_atBot _ _ premium _ hb hω
  exact insuranceRuinDrift_positive_safety_from_atBot P E X h.wait_measurable h.claim_measurable
    rate h.rate_pos h.wait_law h.wait_independent h.waits_independent_claims
    capital premium h.capital_nonneg h.premium_pos hneg

/-- Full literal p>λμ clause, with the original capital0 boundary included. -/
theorem insurancePoissonRuinDrift_above_mean_not_certain
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (hp : mean*rate < premium) :
    P {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤} < 1 := by
  have hsurv := insurancePoissonRuinDrift_above_mean_survival h hp
  have hm := (insurancePoissonRuin_full_source_theorem P E X h.wait_measurable h.claim_measurable
    rate h.rate_pos h.wait_law h.wait_independent capital premium h.capital_nonneg h.premium_pos).2.1
  let A : Set Ω := {ω |
    insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤}
  have he : {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium = ⊤} = Aᶜ := by
    ext ω
    simp only [A, mem_compl_iff, mem_ofPred_eq, not_lt, top_le_iff]
  have hc : P {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium = ⊤} =
      1-P A := by
    rw [he, measure_compl₀ hm (measure_ne_top _ _), measure_univ]
  by_contra hn
  have hA : P A = 1 := le_antisymm (prob_le_one) (le_of_not_gt hn)
  rw [hc,hA,tsub_self] at hsurv
  exact (lt_irrefl (0:ℝ≥0∞)) hsurv

end ProSto.Poisson
