import ProSto.Poisson.InsuranceFortuneTrajectories
import ProSto.Poisson.InsurancePoissonRuinDriftModel
import ProSto.Martingales.IIDStrongLawReverseSourceTheorem

/-! Exam2025:105–122, first insurance question on the original sample space.
The original positive claim variance implies that the actual iid mark sequence
is almost surely not identically zero. Hence the actual fortune is almost
surely discontinuous, right-continuous, and never nonincreasing. Its exact
nondecreasing criterion retains signed marks; no nonnegativity premise is added.
This packet is isolated pending independent source/code review. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace ProSto.Poisson

theorem InsurancePoissonRuinDriftModel.ae_exists_nonzero_claim
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    ∀ᵐ ω ∂P, ∃ n, X n ω ≠ 0 := by
  let Z : ℕ → Ω → ℝ := fun n ω => (X n ω)^2
  have hm : ∀ n, Measurable (Z n) := fun n => (h.claim_measurable n).pow_const 2
  have hi : iIndepFun Z P := by
    simpa only [Z, Function.comp_def] using
      h.claim_independent.comp (fun (_ : ℕ) (x : ℝ) => x^2)
        (fun _ => measurable_id.pow_const 2)
  have heq : ∀ n, IdentDistrib (Z n) (Z 0) P P :=
    fun n => (h.claim_identical n).comp (measurable_id.pow_const 2)
  have hint : Integrable (Z 0) P := h.claim_memLp_two.integrable_sq
  have hlln := (ProSto.Martingales.iidStrongLaw_reverse_source Z hm hi heq hint).1
  filter_upwards [hlln] with ω hω
  by_contra hn
  have hzero : ∀ n, X n ω = 0 := by simpa only [not_exists, not_not] using hn
  have hz : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 second) := by
    simpa [Z, hzero, h.claim_second] using hω
  have hsecond : (0:ℝ) = second := tendsto_nhds_unique tendsto_const_nhds hz
  have hp := h.claim_variance_pos
  nlinarith [sq_nonneg mean]

theorem insuranceFortune_trajectories_full_source
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, ContinuousWithinAt
        (insuranceRuinFortune (fun n => E n ω) (fun n => X n ω) capital premium) (Ici t) t) ∧
      (¬ Continuous (insuranceRuinFortune (fun n => E n ω) (fun n => X n ω) capital premium)) ∧
      (¬ Antitone (insuranceRuinFortune (fun n => E n ω) (fun n => X n ω) capital premium)) ∧
      (Monotone (insuranceRuinFortune (fun n => E n ω) (fun n => X n ω) capital premium) ↔
        ∀ n, X n ω ≤ 0) := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate h.rate_pos h.wait_law h.wait_independent,
    h.ae_exists_nonzero_claim] with ω hclock hclaim
  refine ⟨insuranceFortune_rightContinuous _ _ _ _ hclock.1 hclock.2, ?_,
    insuranceFortune_not_antitone _ _ _ _ hclock.1 hclock.2 h.premium_pos,
    insuranceFortune_monotone_iff _ _ _ _ hclock.1 hclock.2 h.premium_pos.le⟩
  intro hc
  have hz := insuranceFortune_continuous_implies_zero_marks _ _ _ _ hclock.1 hclock.2 hc
  obtain ⟨n, hn⟩ := hclaim
  exact hn (hz n)

end ProSto.Poisson
