import ProSto.Basics.StableLevyOriginalStepAllFiniteHorizons
import ProSto.Basics.StableDomainOfAttractionNormalizationExists

/-! Corrected source ch-brownien194–197, finite-horizon step-J1 stage.
For actual iid increments on their arbitrary original space, explicit
regular-varying asymmetric tails derive the integer normalization and
bounded canonical compensation. The actual full step walk converges
weakly in the genuine J1 space on every finite horizon, including zero.
No extra moment, density, stable-input law, tightness or path-limit
contract is assumed. This is NOT full half-line trajectory closure and
is NOT the literal polygonal-M1 conclusion; those remain separate. The
accepted infinite-variance Gaussian-boundary counterexample is unchanged. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_original_space_step_finite_horizon_J1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (T : ℝ≥0) :
    TendstoInDistribution
      (fun n => stableLevyOriginalJ1Trajectory X μ (stableDomainIntegerNormalization μ) n T) atTop
      (stableLevyCanonicalJ1Trajectory α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one T)
      (fun _ => P) (stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one) :=
  stableDomain_original_step_all_finite_horizons_J1 P X hm μ hi hl h _ (stableDomain_normalization_from_tails μ h) T

end ProSto.Basics
