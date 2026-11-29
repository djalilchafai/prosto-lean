import ProSto.Poisson.InsurancePoissonRuinLadderHeightLimit
import ProSto.Poisson.InsurancePoissonRuinDriftCertain

/-! The printed stopping-time/strong-Markov ladder proof, exam2025:437–444.
This supplements the previously accepted premium conclusion with its literal
iterated-crossing route, on the original sample space and at capital zero. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

/-- Hypothetical almost-sure crossing gives the actual source limsup +∞,
via the recursively constructed stopping times and their derived restart laws. -/
theorem InsurancePoissonRuinDriftModel.ladder_crossing_forces_limsup
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (hcross : ∀ᵐ ω ∂P, ∃ n, capital <
      insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) premium n) :
    ∀ᵐ ω ∂P, limsup (fun n =>
      (insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) premium n : EReal)) atTop = ⊤ := by
  apply insuranceRuinLadder_limsup_top P (insuranceRuinDriftIncrement E X premium)
    h.increment_measurable h.increment_independent h.increment_identical capital h.capital_nonneg
  filter_upwards [hcross] with ω hω
  exact (insuranceRuinLadderFirstCrossing_ne_top_iff _ capital h.capital_nonneg ω).mpr hω

/-- The actual ladder contradiction, using the negative drift derived from
the original finite-second-moment insurance hypotheses. -/
theorem insurancePoissonRuinLadder_crossing_not_almost_sure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (hp : mean*rate < premium) :
    ¬ (∀ᵐ ω ∂P, ∃ n, capital <
      insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) premium n) := by
  intro hcross
  have hb : mean-premium/rate < 0 := by
    have hh := (lt_div_iff₀ h.rate_pos).mpr hp
    linarith
  have hlimsup := h.ladder_crossing_forces_limsup hcross
  obtain ⟨ω,hlim,havg⟩ := (hlimsup.and h.walk_average).exists
  have hBot := insuranceRuinDrift_walk_atBot (fun i => E i ω) (fun i => X i ω) premium _ hb havg
  have hle : ∀ᶠ n in atTop,
      (insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) premium n : EReal) ≤ 0 := by
    filter_upwards [hBot.eventually (eventually_le_atBot (0:ℝ))] with n hn
    exact_mod_cast hn
  have hh := Filter.limsup_le_of_le (by isBoundedDefault) hle
  rw [hlim] at hh
  exact (not_le_of_gt (EReal.coe_lt_top 0)) hh

/-- The printed route yields the original strict-ruin probability conclusion.
Neither a safety event nor a supplied survival/ladder contract is a premise. -/
theorem insurancePoissonRuinLadder_above_mean_not_certain
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (hp : mean*rate < premium) :
    P {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤} < 1 := by
  have hr := insurancePoissonRuin_full_source_theorem P E X h.wait_measurable h.claim_measurable
    rate h.rate_pos h.wait_law h.wait_independent capital premium h.capital_nonneg h.premium_pos
  rw [hr.2.2]
  apply lt_of_le_of_ne (prob_le_one)
  intro heq
  have hs := measurableSet_insuranceRuinWalkSup_gt E X h.wait_measurable h.claim_measurable capital premium
  have hae : ∀ᵐ ω ∂P, (capital : EReal) <
      insuranceRuinWalkSup (fun i => E i ω) (fun i => X i ω) premium :=
    (mem_ae_iff_prob_eq_one hs).mpr heq
  apply insurancePoissonRuinLadder_crossing_not_almost_sure h hp
  filter_upwards [hae] with ω hω
  exact (insuranceRuinWalkSup_gt_iff _ _ capital premium).mp hω

end ProSto.Poisson
