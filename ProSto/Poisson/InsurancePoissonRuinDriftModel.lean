import ProSto.Poisson.InsurancePoissonRuinFullSourceTheorem
import ProSto.Poisson.PpsCharacterizationRecoveredWaitMap

/-!
# Original insurance hypotheses for the three drift regimes

Source: examen-prosto-2025-2026.tex:105–119,133–137. The original independence
premise concerns the actual Poisson count path and the actual claim sequence.
Independence of the waits is recovered through measurable arrival differences,
not silently substituted as a stronger raw premise.
-/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

/-- Only the original model data; no drift, supremum or convergence contract. -/
structure InsurancePoissonRuinDriftModel
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E X : ℕ → Ω → ℝ) (rate mean second capital premium : ℝ) : Prop where
  wait_measurable : ∀ n, Measurable (E n)
  claim_measurable : ∀ n, Measurable (X n)
  rate_pos : 0 < rate
  wait_law : ∀ n, HasLaw (E n) (expMeasure rate) P
  wait_independent : iIndepFun E P
  claim_independent : iIndepFun X P
  claim_identical : ∀ n, IdentDistrib (X n) (X 0) P P
  claim_memLp_two : MemLp (X 0) 2 P
  claim_mean : (∫ ω, X 0 ω ∂P) = mean
  claim_second : (∫ ω, (X 0 ω)^2 ∂P) = second
  claim_variance_pos : 0 < second-mean^2
  process_independent : IndepFun (fun ω n => X n ω)
    (fun ω => sourcePoissonPath (fun n => E n ω)) P
  premium_pos : 0 < premium
  capital_nonneg : 0 ≤ capital

/-- The original N⊥X premise implies E⊥X through actual measurable jump times.
Only an AE inverse is used; no false raw-filtration equality is asserted. -/
theorem InsurancePoissonRuinDriftModel.waits_independent_claims
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    IndepFun (fun ω n => X n ω) (fun ω n => E n ω) P := by
  have hi := h.process_independent.comp measurable_id ppsSourceRecoveredWaits_measurable
  have he : (ppsSourceRecoveredWaits ∘ (fun ω => sourcePoissonPath (fun n => E n ω))) =ᵐ[P]
      (fun ω n => E n ω) := by
    filter_upwards [sourcePoisson_clock_good_ae P E rate h.rate_pos h.wait_law h.wait_independent]
      with ω hω
    exact ppsSourceRecoveredWaits_canonical_inverse _ hω.1 hω.2
  exact hi.congr Filter.EventuallyEq.rfl he

end ProSto.Poisson
