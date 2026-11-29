import ProSto.Basics.StableLevyOriginalPoissonizedTrajectoryLaw
import ProSto.Basics.StableLevyOriginalRareCompoundTrajectoryLimit
import ProSto.Basics.StableLevyDistributionEventualLawTransport

/-! Genuine finite-horizon weak J1 limit of the actual original large
array run on an independently adjoined exponential clock. All thinning
and actual path-law identification steps are derived. The clock
comparison with the original deterministic walk is still separate. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_original_poissonized_large_J1_distribution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε) (T : ℝ≥0) (hT : 0 < T) :
    letI (n : ℕ) := stableLevyOriginalPoissonizationInput_probability P
      (stableLevyOriginalPoissonizationRate n) (stableLevyOriginalPoissonizationRate_positive n)
    letI := stableLevyLargeJumpInput_probability α p ε h.alpha_pos h.balance_nonneg h.balance_le_one hε
    TendstoInDistribution (fun n => stableLevyOriginalPoissonizedLargeJ1Trajectory X μ a ε n T) atTop
      (stableLevyLargeJumpJ1Trajectory α p ε T)
      (fun n => stableLevyOriginalPoissonizationInput P (stableLevyOriginalPoissonizationRate n))
      (stableLevyLargeJumpInput α p ε) := by
  haveI (n : ℕ) := stableLevyOriginalPoissonizationInput_probability P
    (stableLevyOriginalPoissonizationRate n) (stableLevyOriginalPoissonizationRate_positive n)
  haveI (n : ℕ) := stableLevyCompoundPathInput_probability
    (stableLevyLargeJumpMarkProbability μ a ε n) (stableLevyOriginalRareCompoundRate μ a ε n)
    (stableLevyOriginalRareCompoundRate_positive μ a ε n)
  haveI := stableLevyLargeJumpInput_probability α p ε h.alpha_pos h.balance_nonneg h.balance_le_one hε
  apply stableLevy_distribution_transport_eventual_laws _ _ _ _ _ _ _ _
    (stableLevy_original_rare_compound_J1_distribution μ h a ha ε hε T hT)
    (fun n => (stableLevyOriginalPoissonizedLargeJ1Trajectory_measurable X hm μ a ε n T).aemeasurable)
    (stableLevyLargeJumpJ1Trajectory_measurable α p ε T).aemeasurable _ rfl
  filter_upwards [stableLevyOriginalRareCompoundRate_eventually_eq μ h a ha ε hε,
    eventually_gt_atTop (0 : ℕ)] with n heq hn
  have hp : 0 < (stableLevyRareJumpProbability μ a ε n : ℝ) := by
    have hh := stableLevyOriginalRareCompoundRate_positive μ a ε n
    rw [heq] at hh
    exact pos_of_mul_pos_right hh (Nat.cast_nonneg n)
  symm
  rw [stableLevyOriginalPoissonizedLargeJ1Trajectory_law P X hm μ hi hl a ε n hn _
    (stableLevyOriginalPoissonizationRate_positive n) hp T,
    stableLevyOriginalPoissonizationRate_eq n hn,← heq]

end ProSto.Basics
