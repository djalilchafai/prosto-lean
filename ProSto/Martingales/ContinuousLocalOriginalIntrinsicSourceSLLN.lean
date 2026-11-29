import ProSto.Martingales.ContinuousLocalOriginalIntrinsicBracketExistence
import ProSto.Martingales.ContinuousLocalOriginalIntrinsicRepresentative
import ProSto.Martingales.ContinuousLocalSourceTerminalSLLN

/-! Original-filtration intrinsic-clock and literal terminal-event SLLN
assembly for the actual source predicate. This does not assert the separate
unqualified fixed-RAW-clock intrinsic reverse implication. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_original_intrinsic_terminal_slln {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P M A ∧
      IsSourceContinuousQuadraticVariation F P M A ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => (A t ω : EReal)) atTop
        (𝓝 (sourceContinuousBracketTerminal A ω))) ∧
      (∀ᵐ ω ∂P, sourceContinuousBracketTerminal A ω=⊤ →
        Tendsto (fun t : ℝ≥0 => M t ω/A t ω) atTop (𝓝 0)) ∧
      (∀ C : ℝ≥0 → Ω → ℝ, IsSourceContinuousQuadraticVariation F P M C →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, C t ω=A t ω) ∧
      (∀ C : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P M C →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, C t ω=A t ω) := by
  obtain ⟨A,hI,hQ⟩ := continuousLocal_original_intrinsicBracket_exists P F M hM
  have hs := continuousLocal_actualQV_divergence_slln P F M A hM hQ
  refine ⟨A,hI,hQ,?_,?_,?_,?_⟩
  · exact hQ.monotone_ae.mono (fun ω hm => continuousLocal_terminalClock_limit A ω hm)
  · filter_upwards [hQ.monotone_ae,hs] with ω hm hsω
    intro ht
    exact hsω ((continuousLocal_terminalClock_eq_top_iff A ω hm).mp ht)
  · intro C hC
    exact hC.indistinguishable hQ
  · intro C hC
    exact (continuousLocal_intrinsicBracket_actualQV P F M C hC).indistinguishable hQ

 theorem continuousLocal_original_predictable_terminal_slln {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsStronglyPredictable F A ∧ (∀ ω, A 0 ω=0) ∧
      IsSourceContinuousQuadraticVariation F P M A ∧
      (∃ B : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P M B ∧
        ∀ᵐ ω ∂P, ∀ t, A t ω=B t ω) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => (A t ω : EReal)) atTop
        (𝓝 (sourceContinuousBracketTerminal A ω))) ∧
      (∀ᵐ ω ∂P, sourceContinuousBracketTerminal A ω=⊤ →
        Tendsto (fun t : ℝ≥0 => M t ω/A t ω) atTop (𝓝 0)) := by
  obtain ⟨A,hAp,hA0,hAQ,hRep⟩ := continuousLocal_original_predictableBracketRepresentative_exists P F M hM
  have hs := continuousLocal_actualQV_divergence_slln P F M A hM hAQ
  refine ⟨A,hAp,hA0,hAQ,hRep,?_,?_⟩
  · exact hAQ.monotone_ae.mono (fun ω hm => continuousLocal_terminalClock_limit A ω hm)
  · filter_upwards [hAQ.monotone_ae,hs] with ω hm hsω
    intro ht
    exact hsω ((continuousLocal_terminalClock_eq_top_iff A ω hm).mp ht)

end
end ProSto.Martingales
