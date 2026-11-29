import ProSto.Martingales.ContinuousLocalL2BracketIdentification
import ProSto.Martingales.ContinuousLocalOriginalPredictableVersion

/-! The scalar continuous true-L2 bracket identity in the footnote at
ch-martingales.tex1428-1429, in its actual square-integrable true-martingale
context. The original filtration is arbitrary. A predictable left-clock
representative is constructed, with actual source QV and true classical
compensation; every actual right-clock version agrees indistinguishably.
This does not assert generic continuous-local intrinsic existence or the
separate cadlag/BDG/general stochastic-integral clauses of the footnote. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_actualQV_difference_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A C : ℝ≥0 → Ω → ℝ)
    (hA : IsSourceContinuousQuadraticVariation F P M A)
    (hC : IsSourceContinuousQuadraticVariation F P M C) :
    Martingale (fun t ω => A t ω-C t ω) F P := by
  apply (martingale_zero ℝ F P).congr (fun t => (hA.adapted t).sub (hC.adapted t))
  intro t
  filter_upwards [hA.indistinguishable hC] with ω hω
  change (0 : ℝ)=A t ω-C t ω
  rw [hω t]
  ring

 theorem continuousTrueL2_brackets_continuous_footnote {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (h2 : ∀ t, MemLp (M t) 2 P) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsStronglyPredictable F A ∧ (∀ ω, A 0 ω=0) ∧
      IsSourceContinuousBracket F P M A ∧ IsSourceContinuousQuadraticVariation F P M A ∧
      Martingale (fun t ω => (M t ω)^2-A t ω) F P ∧
      Martingale (fun t ω => (M t ω)^2-(M 0 ω)^2-A t ω) F P ∧
      (∀ T, Integrable (A T) P ∧
        (∫ ω, A T ω ∂P)=(∫ ω, (M T ω)^2 ∂P)-(∫ ω, (M 0 ω)^2 ∂P)) ∧
      ∀ C : ℝ≥0 → Ω → ℝ, IsSourceContinuousQuadraticVariation F P M C →
        (∀ᵐ ω ∂P, ∀ t, C t ω=A t ω) ∧ Martingale (fun t ω => C t ω-A t ω) F P := by
  obtain ⟨B,hBI,hBQ,hBM,hBmom⟩ := continuousLocal_true_l2_bracket_exists P F M hM hc h2
  obtain ⟨A,hAp,hA0,hAQ,he⟩ := continuousLocal_actualQV_predictable_version hBQ
  have hAI := continuousLocal_true_l2_actualQV_intrinsic P F M A hM hc h2 hAQ
  have hComp := continuousLocal_true_l2_actualQV_compensators P F M A hM hc h2 hAQ
  refine ⟨A,hAp,hA0,hAI,hAQ,hComp.2.2,hComp.2.1,?_,?_⟩
  · intro T
    exact ⟨continuousLocal_true_l2_actualQV_integrable hM h2 hAQ T,
      continuousLocal_true_l2_actualQV_mean P F M A hM hc h2 hAQ T⟩
  · intro C hC
    exact ⟨hC.indistinguishable hAQ,continuousLocal_actualQV_difference_martingale P F M C A hC hAQ⟩

end
end ProSto.Martingales
