import ProSto.Martingales.SourceBracketRemarks
import ProSto.Martingales.ContinuousLocalIntrinsicBracketActualQV

/-!
# Footnote, lines 1428–1429: the two brackets coincide for continuous martingales

Source: `ch-martingales.tex:1428–1429`. For a continuous-time martingale with
continuous paths and square-integrable values, there is a strongly predictable
bracket `A` (oblique bracket: compensator of `M²`) which is the actual
quadratic variation; every continuous oblique bracket `C` and every quadratic
variation `C` is indistinguishable from `A`.
-/
open MeasureTheory Filter
open scoped NNReal
namespace ProSto.Martingales

theorem source_continuous_brackets_coincide_full {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (h2 : ∀ t, MemLp (M t) 2 P) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsStronglyPredictable F A ∧ (∀ ω, A 0 ω = 0) ∧
      IsSourceContinuousBracket F P M A ∧ IsSourceContinuousQuadraticVariation F P M A ∧
      Martingale (fun t ω => (M t ω) ^ 2 - A t ω) F P ∧
      (∀ C : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P M C →
        ∀ᵐ ω ∂P, ∀ t, C t ω = A t ω) ∧
      ∀ C : ℝ≥0 → Ω → ℝ, IsSourceContinuousQuadraticVariation F P M C →
        ∀ᵐ ω ∂P, ∀ t, C t ω = A t ω := by
  obtain ⟨A, h1, h2', h3, h4, h5, hQ⟩ := source_continuous_brackets_coincide P F M hM hc h2
  exact ⟨A, h1, h2', h3, h4, h5,
    fun C hC => (continuousLocal_intrinsicBracket_actualQV P F M C hC).indistinguishable h4, hQ⟩

end ProSto.Martingales
