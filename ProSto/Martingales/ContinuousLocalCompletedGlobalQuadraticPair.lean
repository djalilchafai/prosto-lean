import ProSto.Martingales.ContinuousLocalGlobalQuadraticPair

/-! Genuine global intrinsic and actual source-QV clocks on the constructed
complete auxiliary model, from the original unrestricted continuous-local
source class. There is no original completeness/initial-moment, supplied
bracket/clock-family/compatibility, or target mesh-limit hypothesis.
Original-filtration clock transport and the full source SLLN wrapper remain
separate obligations. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_completed_global_quadratic_pair {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    ∃ X A : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
      IsSourceContinuousBracket (continuousLocalCompletedAugmentedFiltration P F) P.completion X A ∧
      IsSourceContinuousQuadraticVariation (continuousLocalCompletedAugmentedFiltration P F) P.completion X A ∧
      (∀ ω, Continuous (fun t => X t ω)) ∧ (∀ ω, X 0 ω=0) ∧
      (∀ ω, Continuous (fun t => A t ω)) ∧ (∀ ω, A 0 ω=0) ∧
      (∀ ω, Monotone (fun t => A t ω)) ∧
      ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, M t ω-M 0 ω=X t ω := by
  letI : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  obtain ⟨X,L,C,hx,hxc,hx0,he⟩ := continuousLocal_completed_localizedClockFamily P F M hM
  obtain ⟨A,ha,hq,hac,ha0,ham⟩ := continuousLocal_complete_global_quadratic_pair
    (continuousLocalCompletedAugmentedFiltration_complete P F) hx hxc C
  exact ⟨X,A,ha,hq,hxc,hx0,hac,ha0,ham,he⟩

end
end ProSto.Martingales
