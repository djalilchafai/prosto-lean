import ProSto.Basics.StableLevyOriginalPoissonizedTrajectoryLimit
import ProSto.Basics.StableLevyOriginalClockComparisonVanishing
import ProSto.Basics.StableLevyDistributionCoupledMetricTransfer
import ProSto.Basics.StableLevyDistributionLawTransport

/-! Genuine original-space J1 limit of the linearly compensated large
walk. The actual Poissonized limit is transferred by the derived clock
comparison, and the independent auxiliary coordinate is then removed by
its exact projection law. No clock, path-limit or tightness premise is
introduced. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_original_large_linear_J1_distribution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε) (T : ℝ≥0) (hT : 0 < T) :
    letI := stableLevyLargeJumpInput_probability α p ε h.alpha_pos h.balance_nonneg h.balance_le_one hε
    TendstoInDistribution (fun n => stableLevyOriginalLargeLinearJ1Trajectory X μ a ε n T) atTop
      (stableLevyLargeJumpJ1Trajectory α p ε T) (fun _ => P) (stableLevyLargeJumpInput α p ε) := by
  haveI (n : ℕ) := stableLevyOriginalPoissonizationInput_probability P
    (stableLevyOriginalPoissonizationRate n) (stableLevyOriginalPoissonizationRate_positive n)
  haveI := stableLevyLargeJumpInput_probability α p ε h.alpha_pos h.balance_nonneg h.balance_le_one hε
  have hh := stableLevy_distribution_coupled_metric_transfer _ _ _ _ _
    (stableLevy_original_poissonized_large_J1_distribution P X hm μ hi hl h a ha ε hε T hT)
    (fun n => stableLevyOriginalPoissonizedLargeJ1Trajectory_measurable X hm μ a ε n T)
    (fun n => (stableLevyOriginalLargeLinearJ1Trajectory_measurable X hm μ a ε n T).comp measurable_snd)
    (fun r hr => stableLevy_original_clock_comparison_probability_tendsto P X hm μ hi hl h a ha ε hε T hT r hr)
  apply stableLevy_distribution_transport_laws _ _ _ _ _ _ _ _ hh
    (fun n => (stableLevyOriginalLargeLinearJ1Trajectory_measurable X hm μ a ε n T).aemeasurable)
    (stableLevyLargeJumpJ1Trajectory_measurable α p ε T).aemeasurable _ rfl
  intro n
  haveI := ProSto.Poisson.sourcePoissonGoodClockLaw_probability _ (stableLevyOriginalPoissonizationRate_positive n)
  have hsnd : MeasurePreserving (Prod.snd : ProSto.Poisson.SourcePoissonGoodClock × Ω → Ω)
      (stableLevyOriginalPoissonizationInput P (stableLevyOriginalPoissonizationRate n)) P := measurePreserving_snd
  change Measure.map (stableLevyOriginalLargeLinearJ1Trajectory X μ a ε n T ∘ Prod.snd) _ = _
  rw [← Measure.map_map (stableLevyOriginalLargeLinearJ1Trajectory_measurable X hm μ a ε n T)
    measurable_snd,hsnd.map_eq]

end ProSto.Basics
