import ProSto.Poisson.InsuranceCompoundPoissonCentralLimit

/-! Full compound-Poisson LLN/CLT question, original exam126–129 with model
105–119. Actual iid real claims may have either sign and only a finite second
moment; actual Poisson-path independence is retained. The Gaussian limit has
variance μa, where a=E(X₁²), not μ Var(X₁). -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Poisson

theorem insuranceCompoundPoisson_full_source
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    (∀ t : ℝ≥0, Measurable (insuranceCompoundPoissonSum E X t) ∧
      Measurable (insuranceCompoundPoissonFluctuation E X rate mean t)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => insuranceCompoundPoissonSum E X t ω / (t : ℝ))
      atTop (𝓝 (mean * rate))) ∧
    Tendsto (fun t : ℝ≥0 => insuranceCompoundPoissonFluctuationLaw P E X
      h.wait_measurable h.claim_measurable rate mean t) atTop
      (𝓝 (gaussianReal 0 (Real.toNNReal (rate * second))).toProbabilityMeasure) := by
  refine ⟨fun t => ⟨insuranceCompoundPoissonSum_measurable E X h.wait_measurable h.claim_measurable t,
    insuranceCompoundPoissonFluctuation_measurable E X h.wait_measurable h.claim_measurable rate mean t⟩,
    ?_, h.compound_centralLimit⟩
  have hlaw := insuranceCompoundPoisson_strongLaw P E X h.wait_measurable h.claim_measurable rate
    h.rate_pos h.wait_law h.wait_independent h.claim_independent h.claim_identical
    (h.claim_memLp_two.integrable (by norm_num))
  simpa only [h.claim_mean] using hlaw

end ProSto.Poisson
