import ProSto.Martingales.ContinuousLocalSourceQuadraticSLLN
import ProSto.Martingales.ContinuousLocalCompleteIntrinsicQuadraticEquivalence
import ProSto.Martingales.ContinuousLocalTerminalClock

/-! Printed terminal-clock form of the French divergence-event assertion.
The original-space quadratic clock is genuinely constructed from the source
local martingale, is unique, and agrees with every intrinsic bracket. Full
intrinsic existence is separately explicit on the null-complete domain; no
such completeness premise is added to the original-space QV/SLLN endpoint. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_source_terminal_slln {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsSourceContinuousQuadraticVariation F P M A ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => (A t ω : EReal)) atTop
        (𝓝 (sourceContinuousBracketTerminal A ω))) ∧
      (∀ᵐ ω ∂P, sourceContinuousBracketTerminal A ω=⊤ →
        Tendsto (fun t : ℝ≥0 => M t ω/A t ω) atTop (𝓝 0)) ∧
      (∀ C : ℝ≥0 → Ω → ℝ, IsSourceContinuousQuadraticVariation F P M C →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, C t ω=A t ω) ∧
      (∀ C : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P M C →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, C t ω=A t ω) := by
  obtain ⟨A,hA,hs⟩ := continuousLocal_source_slln_with_constructed_clock P F M hM
  refine ⟨A,hA,?_,?_,?_,?_⟩
  · exact hA.monotone_ae.mono (fun ω hω => continuousLocal_terminalClock_limit A ω hω)
  · filter_upwards [hA.monotone_ae,hs] with ω hmω hsω
    intro htop
    exact hsω ((continuousLocal_terminalClock_eq_top_iff A ω hmω).mp htop)
  · intro C hC
    exact hC.indistinguishable hA
  · intro C hC
    exact (continuousLocal_intrinsicBracket_actualQV P F M C hC).indistinguishable hA

 theorem continuousLocal_complete_source_terminal_slln {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (hF : BrownianCompleteFiltration P F)
    (M : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P M A ∧
      IsSourceContinuousQuadraticVariation F P M A ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => (A t ω : EReal)) atTop
        (𝓝 (sourceContinuousBracketTerminal A ω))) ∧
      (∀ᵐ ω ∂P, sourceContinuousBracketTerminal A ω=⊤ →
        Tendsto (fun t : ℝ≥0 => M t ω/A t ω) atTop (𝓝 0)) := by
  obtain ⟨A,hA,hl,hs,_,_⟩ := continuousLocal_source_terminal_slln P F M hM
  exact ⟨A,continuousLocal_complete_actualQV_intrinsic hF M A hM hA,hA,hl,hs⟩

end
end ProSto.Martingales
