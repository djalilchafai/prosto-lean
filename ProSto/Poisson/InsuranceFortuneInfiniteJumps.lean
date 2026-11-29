import ProSto.Poisson.InsuranceFortuneTrajectoriesFullSourceTheorem
import Mathlib.Probability.BorelCantelli
/-! Exam369–372: actual indicator coins1_{X_n != 0} are iid with positive head probability. Independent-event Borel–Cantelli gives arbitrarily late nonzero claims, and the actual positive nonexplosive clock yields actual nonzero jumps beyond every time. No infinite-jump, clock or coin target contract is assumed.
Unimported continuation pending distinct source/code review. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

theorem InsurancePoissonRuinDriftModel.nonzero_claim_probability_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    P {ω | X 0 ω ≠ 0} ≠ 0 := by
  intro hn
  have hz : X 0 =ᵐ[P] fun _ => 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    exact hn
  have hsq : (∫ ω, (X 0 ω)^2 ∂P) = 0 := by
    calc
      _ = ∫ _ : Ω, (0:ℝ)^2 ∂P := integral_congr_ae (by filter_upwards [hz] with ω hω; rw [hω])
      _ = 0 := by simp
  have hs : second = 0 := h.claim_second.symm.trans hsq
  have hp := h.claim_variance_pos
  nlinarith [sq_nonneg mean]

theorem InsurancePoissonRuinDriftModel.nonzero_claim_coin_events_independent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    iIndepSet (fun n => {ω | X n ω ≠ 0}) P := by
  have hm (n : ℕ) : MeasurableSet {ω | X n ω ≠ 0} :=
    (measurableSet_eq_fun (h.claim_measurable n) measurable_const).compl
  apply (iIndepSet_iff_meas_biInter hm).mpr
  intro s
  simpa only [Set.preimage_ofPred_eq] using
    h.claim_independent.measure_inter_preimage_eq_mul s
      (sets := fun _ => {x : ℝ | x ≠ 0}) (fun _ _ => (measurableSet_singleton (0:ℝ)).compl)

/-- Exactly the source indicator coin 1_{X_n ≠ 0}. -/
def insuranceFortuneClaimCoin {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ({x : ℝ | x ≠ 0}.indicator (fun _ => 1)) (X n ω)

theorem InsurancePoissonRuinDriftModel.nonzero_claim_coins_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    iIndepFun (insuranceFortuneClaimCoin X) P ∧
    (∀ n, IdentDistrib (insuranceFortuneClaimCoin X n) (insuranceFortuneClaimCoin X 0) P P) ∧
    (∀ n ω, insuranceFortuneClaimCoin X n ω = 0 ∨ insuranceFortuneClaimCoin X n ω = 1) ∧
    P {ω | insuranceFortuneClaimCoin X 0 ω = 1} ≠ 0 := by
  let f : ℝ → ℝ := {x : ℝ | x ≠ 0}.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator (measurableSet_singleton (0:ℝ)).compl
  have hi : iIndepFun (insuranceFortuneClaimCoin X) P := h.claim_independent.comp (fun _ => f) (fun _ => hf)
  have heq (n : ℕ) : IdentDistrib (insuranceFortuneClaimCoin X n) (insuranceFortuneClaimCoin X 0) P P :=
    (h.claim_identical n).comp hf
  refine ⟨hi, heq, ?_, ?_⟩
  · intro n ω
    by_cases hx : X n ω = 0 <;> simp [insuranceFortuneClaimCoin, hx]
  · have he : {ω | insuranceFortuneClaimCoin X 0 ω = 1} = {ω | X 0 ω ≠ 0} := by
      ext ω
      by_cases hx : X 0 ω = 0 <;> simp [insuranceFortuneClaimCoin, hx]
    rw [he]
    exact h.nonzero_claim_probability_ne_zero

theorem InsurancePoissonRuinDriftModel.ae_arbitrarily_late_nonzero_claims
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ n, k ≤ n ∧ X n ω ≠ 0 := by
  let A : ℕ → Set Ω := fun n => {ω | X n ω ≠ 0}
  have hm (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_eq_fun (h.claim_measurable n) measurable_const).compl
  have heq (n : ℕ) : P (A n) = P (A 0) :=
    (h.claim_identical n).measure_mem_eq (measurableSet_singleton (0:ℝ)).compl
  have hsum : (∑' n, P (A n)) = ⊤ := by
    simp_rw [heq]
    exact ENNReal.tsum_const_eq_top_of_ne_zero h.nonzero_claim_probability_ne_zero
  have hbc := measure_limsup_eq_one hm h.nonzero_claim_coin_events_independent hsum
  have hae : ∀ᵐ ω ∂P, ω ∈ limsup A atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).mpr hbc
  filter_upwards [hae] with ω hω
  exact frequently_atTop.mp (mem_limsup_iff_frequently_mem.mp hω)

/-- Infinitely many actual nonzero jumps, stated as jumps beyond every time. -/
theorem insuranceFortune_arbitrarily_late_actual_jumps
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ (u : ℝ≥0) (n : ℕ),
      (u:ℝ) = sourcePoissonArrival (fun i => E i ω) (n+1) ∧ t < u ∧
      Tendsto (insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) capital premium)
        (𝓝[Set.Iio u] u) (𝓝 (capital+premium*(u:ℝ)-∑ i ∈ Finset.range n, X i ω)) ∧
      insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) capital premium u ≠
        capital+premium*(u:ℝ)-∑ i ∈ Finset.range n, X i ω := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate h.rate_pos h.wait_law h.wait_independent,
    h.ae_arbitrarily_late_nonzero_claims] with ω hclock hclaim
  intro t
  obtain ⟨k, hk⟩ := hclock.2 (t:ℝ)
  obtain ⟨n, hkn, hX⟩ := hclaim k
  let u : ℝ≥0 := ⟨sourcePoissonArrival (fun i => E i ω) (n+1),
    Finset.sum_nonneg (fun i _ => (hclock.1 i).le)⟩
  have htu : t < u := by
    change (t:ℝ) < sourcePoissonArrival (fun i => E i ω) (n+1)
    exact hk.trans_le ((sourcePoissonArrival_strictMono _ hclock.1).monotone (by omega))
  refine ⟨u, n, rfl, htu, insuranceFortune_leftLimit_at_arrival _ _ _ _ hclock.1 hclock.2 n, ?_⟩
  have hj := insuranceFortune_at_arrival (fun i => E i ω) (fun i => X i ω) capital premium hclock.1 hclock.2 n
  intro hz
  apply hX
  change insuranceRuinFortune _ _ capital premium u = _ at hj
  linarith

end ProSto.Poisson
