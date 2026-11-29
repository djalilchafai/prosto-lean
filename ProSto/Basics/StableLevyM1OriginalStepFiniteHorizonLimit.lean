import ProSto.Basics.StableLevyM1J1DistanceComparison
import ProSto.Basics.StableLevyOriginalStepFiniteHorizonCorrectedCompanion

/-! Actual original-space step-walk weak convergence in genuine ordered
M1 on every finite horizon, derived from the proved J1 comparison. This
is a step-process prerequisite only; literal polygonal trajectory and
half-line M1 conclusions remain separate obligations. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyOriginalM1Trajectory {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) (ω : Ω) : StableLevyM1Path :=
  stableLevyM1PathOfJ1 (stableLevyOriginalJ1Trajectory X μ a n T ω)

def stableLevyCanonicalM1Trajectory (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : ℝ≥0) (z : ℕ → ℝ) : StableLevyM1Path :=
  stableLevyM1PathOfJ1 (stableLevyCanonicalJ1Trajectory α p hα hα2 hp0 hp1 T z)

theorem stableDomain_original_space_step_finite_horizon_M1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (T : ℝ≥0) :
    TendstoInDistribution
      (fun n => stableLevyOriginalM1Trajectory X μ (stableDomainIntegerNormalization μ) n T) atTop
      (stableLevyCanonicalM1Trajectory α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one T)
      (fun _ => P) (stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one) :=
  TendstoInDistribution.continuous_comp stableLevyM1PathOfJ1_continuous
    (stableDomain_original_space_step_finite_horizon_J1 P X hm μ hi hl h T)

end ProSto.Basics
