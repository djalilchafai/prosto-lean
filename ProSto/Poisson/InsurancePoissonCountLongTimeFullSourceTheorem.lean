import ProSto.Poisson.InsurancePoissonRuinDriftModel
import ProSto.Poisson.PpsLongTimeFullSourceTheorem

/-! Exam2025:123–125, original insurance-count LLN and CLT, on the original
probability space. This is the actual application of the accepted course
PPS limit theorem to the primitive insurance model, not a supplied limit
contract. The separately indexed written-solution proof clauses377–403 remain
subject to their own exact source reconciliation. Unimported pending review. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Poisson

theorem InsurancePoissonRuinDriftModel.count_long_time
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    (∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ≥0 => (sourcePoissonCount (fun i => E i ω) t : ℝ)/(t : ℝ))
      atTop (𝓝 rate)) ∧
    Tendsto (fun t : ℝ≥0 => (P.map (fun ω => Real.sqrt (t : ℝ) *
      ((sourcePoissonCount (fun i => E i ω) t : ℝ)/(t : ℝ)-rate))).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 (Real.toNNReal rate)).toProbabilityMeasure) :=
  pps_lgn_tlc_full_source P E h.wait_measurable rate h.rate_pos h.wait_law h.wait_independent

end ProSto.Poisson
