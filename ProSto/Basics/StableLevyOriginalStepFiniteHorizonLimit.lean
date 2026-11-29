import ProSto.Basics.StableLevyOriginalLargeTrajectoryLimit
import ProSto.Basics.StableLevyDistributionVanishingCutoff

/-! Genuine original-space weak J1 convergence of the full compensated
step walk on each positive finite horizon. The primitive regular-varying
tails and normalization derive the large-walk limits, the canonical
cutoff limit, and the small-jump approximation used in the final assembly.
This does not yet identify the full half-line path topology or prove the
literal polygonal M1 trajectory limit. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_original_step_finite_horizon_J1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (T : ℝ≥0) (hT : 0 < T) :
    TendstoInDistribution (fun n => stableLevyOriginalJ1Trajectory X μ a n T) atTop
      (stableLevyCanonicalJ1Trajectory α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one T)
      (fun _ => P) (stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one) := by
  haveI (k : ℕ) := stableLevyLargeJumpInput_probability α p (stableLevyDyadicRadius k)
    h.alpha_pos h.balance_nonneg h.balance_le_one (stableLevyDyadicRadius_pos k)
  apply stableLevy_distribution_vanishing_cutoff (fun _ => P)
    (fun k => stableLevyLargeJumpInput α p (stableLevyDyadicRadius k))
    (stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one)
    (fun n => stableLevyOriginalJ1Trajectory X μ a n T)
    (fun k n => stableLevyOriginalLargeJ1Trajectory X μ a (stableLevyDyadicRadius k) n T)
    (fun k => stableLevyLargeJumpJ1Trajectory α p (stableLevyDyadicRadius k) T) _
    (fun n => stableLevyOriginalJ1Trajectory_measurable X hm μ a n T)
    (fun k n => stableLevyOriginalLargeJ1Trajectory_measurable X hm μ a _ n T)
    (fun k => stableLevy_original_large_J1_distribution P X hm μ hi hl h a ha _ (stableLevyDyadicRadius_pos k) T hT)
    (stableLevy_dyadic_compound_J1_canonical_distribution α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one T)
  intro r hr
  obtain ⟨ε₀,hε₀,hε₀half,hsmall⟩ := stableLevy_original_large_J1_approximation P X hm μ hi hl h a ha T r r hr hr
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_order.mp stableLevyDyadicRadius_tendsto_zero).2 ε₀ hε₀)
  refine ⟨K,fun k hk => ?_⟩
  exact hsmall (stableLevyDyadicRadius k) (stableLevyDyadicRadius_pos k) ((hK k hk).le)

end ProSto.Basics
