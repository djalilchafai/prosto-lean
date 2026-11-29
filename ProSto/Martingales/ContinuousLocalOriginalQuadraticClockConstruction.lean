import ProSto.Martingales.ContinuousLocalOriginalAdaptedClock
import ProSto.Martingales.ContinuousLocalQuadraticCenteredPathTransport
import ProSto.Martingales.ContinuousLocalCompletedGlobalQuadraticPair

/-! Actual original-filtration source quadratic clocks for the unrestricted
continuous-local class. Raw adaptation is constructed from past finite
quadratic sums; simultaneous AE identity with the genuine auxiliary
intrinsic clock proves continuity and the original all-mesh limit. No
original completeness, initial moments, clock or limit contract is assumed.
The final source SLLN wrapper is separate. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_original_quadratic_clock_exists {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsSourceContinuousQuadraticVariation F P M A ∧
      ∃ X C : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
        IsSourceContinuousBracket (continuousLocalCompletedAugmentedFiltration P F) P.completion X C ∧
        IsSourceContinuousQuadraticVariation (continuousLocalCompletedAugmentedFiltration P F) P.completion X C ∧
        (∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, M t ω-M 0 ω=X t ω) ∧
        (∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, A t ω=C t ω) := by
  letI : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  obtain ⟨X,C,hi,hq,hxc,hx0,hcc,hc0,hcm,he⟩ := continuousLocal_completed_global_quadratic_pair P F M hM
  have hQM := continuousLocal_actualQV_of_centered_paths hq he
  obtain ⟨u,hu,hvalues⟩ := continuousLocal_originalDyadicClockValues_exist hQM
  let A : ℝ≥0 → Ω → ℝ := continuousLocal_originalAdaptedClock M u
  have hIdent : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, A t ω=C t ω :=
    continuousLocal_originalAdaptedClock_identification P.completion (fun t (ω : NullMeasurableSpace Ω P) => M t ω)
      C u (Eventually.of_forall hcc) hvalues
  have hA : IsSourceContinuousQuadraticVariation F P M A := by
    refine { adapted := continuousLocal_originalAdaptedClock_adapted F M hM.1 u
             continuous_ae := ?_
             zero_ae := ?_
             monotone_ae := ?_
             mesh_limit := ?_ }
    · apply (continuousLocalCompletion_ae_iff P _).1
      filter_upwards [hIdent] with ω hω
      exact (hcc ω).congr (fun t => (hω t).symm)
    · apply (continuousLocalCompletion_ae_iff P _).1
      exact hIdent.mono (fun ω hω => (hω 0).trans (hc0 ω))
    · apply (continuousLocalCompletion_ae_iff P _).1
      filter_upwards [hIdent] with ω hω
      intro s t hst
      change A s ω ≤ A t ω
      rw [hω s,hω t]
      exact hcm ω hst
    · intro T
      exact TendstoInMeasure.congr_right (hIdent.mono (fun ω hω => (hω T).symm)) (hQM.mesh_limit T)
  exact ⟨A,hA,X,C,hi,hq,he,hIdent⟩

end
end ProSto.Martingales
