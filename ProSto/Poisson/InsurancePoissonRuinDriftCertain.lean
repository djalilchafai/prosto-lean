import ProSto.Poisson.InsurancePoissonRuinDriftStrongLaw
import ProSto.Poisson.InsurancePoissonRuinDriftModel

/-!
# Certain ruin when premium is below mean claim intensity

Source: examen-prosto-2025-2026.tex:133. This is the SLLN regime only;
the premium-above-mean and critical LIL regimes remain separate obligations.
-/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

/-- The actual original insurance walk has its literal mean drift. -/
theorem InsurancePoissonRuinDriftModel.walk_average
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) premium n/(n:ℝ))
      atTop (𝓝 (mean-premium/rate)) := by
  rw [← h.claim_mean]
  exact insuranceRuinDrift_walk_average P E X h.wait_measurable h.claim_measurable
    rate h.rate_pos h.wait_law h.wait_independent h.claim_independent h.claim_identical
    (h.claim_memLp_two.integrable (by norm_num)) premium

/-- The full original first drift regime, including capital0 and strict ruin. -/
theorem insurancePoissonRuinDrift_below_mean_certain
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (hp : premium < mean*rate) :
    P {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤} = 1 := by
  have hb : 0 < mean-premium/rate := by
    have := (div_lt_iff₀ h.rate_pos).mpr hp
    linarith
  have hae : ∀ᵐ ω ∂P,
      insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤ := by
    filter_upwards [h.walk_average,
      (insurancePoissonRuin_full_source_theorem P E X h.wait_measurable h.claim_measurable
        rate h.rate_pos h.wait_law h.wait_independent capital premium h.capital_nonneg
        h.premium_pos).1] with ω havg hevent
    have ht := insuranceRuinDrift_walk_atTop _ _ premium _ hb havg
    obtain ⟨n, hn⟩ := (ht.eventually (eventually_gt_atTop capital)).exists
    apply hevent.mpr
    exact (insuranceRuinWalkSup_gt_iff _ _ capital premium).mpr ⟨n, hn⟩
  have he : {ω | insuranceRuinTime (fun i => E i ω) (fun i => X i ω) capital premium < ⊤} =ᵐ[P]
      Set.univ := by
    filter_upwards [hae] with ω hω
    exact propext (iff_true_intro hω)
  exact (measure_congr he).trans measure_univ

end ProSto.Poisson
