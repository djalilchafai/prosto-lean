import ProSto.Martingales.ContinuousLocalOriginalIntrinsicBracketExistence
import ProSto.Martingales.ContinuousLocalOriginalPredictableVersion

/-! Exact original-space representative-level meaning of the source clock.
This is an AE representative equivalence, not the unqualified fixed-raw-clock
intrinsic reverse. The latter remains a separate domain question. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_intrinsicRepresentative_iff_actualQV {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M)
    (ha : StronglyAdapted F A) :
    (∃ B : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P M B ∧
      ∀ᵐ ω ∂P, ∀ t, A t ω=B t ω) ↔ IsSourceContinuousQuadraticVariation F P M A := by
  constructor
  · rintro ⟨B,hBI,he⟩
    have hBQ := continuousLocal_intrinsicBracket_actualQV P F M B hBI
    exact continuousLocal_quadraticVariation_of_indistinguishable hBQ ha
      (Eventually.of_forall (fun ω t => rfl)) (he.mono (fun ω hω t => (hω t).symm))
  · intro hAQ
    obtain ⟨B,hBI,hBQ⟩ := continuousLocal_original_intrinsicBracket_exists P F M hM
    exact ⟨B,hBI,hAQ.indistinguishable hBQ⟩

 theorem continuousLocal_original_predictableBracketRepresentative_exists {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsStronglyPredictable F A ∧ (∀ ω, A 0 ω=0) ∧
      IsSourceContinuousQuadraticVariation F P M A ∧
      ∃ B : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P M B ∧
        ∀ᵐ ω ∂P, ∀ t, A t ω=B t ω := by
  obtain ⟨B,hBI,hBQ⟩ := continuousLocal_original_intrinsicBracket_exists P F M hM
  obtain ⟨A,hAp,hA0,hAQ,he⟩ := continuousLocal_actualQV_predictable_version hBQ
  exact ⟨A,hAp,hA0,hAQ,B,hBI,he.mono (fun ω hω t => (hω t).symm)⟩

end
end ProSto.Martingales
