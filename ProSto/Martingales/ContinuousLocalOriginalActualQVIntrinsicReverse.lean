import ProSto.Martingales.ContinuousLocalOriginalCountableCompensation
import ProSto.Martingales.ContinuousLocalOriginalIntrinsicRepresentative
import ProSto.Martingales.ContinuousLocalCompletedGlobalQuadraticPair
import ProSto.Martingales.ContinuousLocalQuadraticCenteredPathTransport

/-! The unrestricted fixed-raw-clock reverse on the actual original
filtration. Primitive actual QV and source local-martingale inputs suffice;
countably valued localizers supply raw stopped adaptation internally. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_original_actualQV_intrinsic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M)
    (hA : IsSourceContinuousQuadraticVariation F P M A) :
    IsSourceContinuousBracket F P M A := by
  letI : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  obtain ⟨X,C,hi,hq,hxc,hx0,hcc,hc0,hcm,heM⟩ := continuousLocal_completed_global_quadratic_pair P F M hM
  have hQA := continuousLocalNullAugmentation_quadraticVariation P.completion
    (continuousLocalCompletionFiltration P F) (continuousLocalCompletion_quadraticVariation P F hA)
  have hQC := continuousLocal_actualQV_of_centered_paths hq heM
  have heA := hQA.indistinguishable hQC
  have heU : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t,
      (M t ω-M 0 ω)^2-A t ω=(X t ω)^2-C t ω := by
    filter_upwards [heM,heA] with ω hm ha
    intro t
    rw [hm t,ha t]
  have hu : StronglyAdapted F (fun t ω => (M t ω-M 0 ω)^2-A t ω) := by
    intro t
    have hp := (hM.1 t).sub ((hM.1 0).mono (F.mono bot_le))
    convert (hp.mul hp).sub (hA.adapted t) using 1
    funext ω
    exact pow_two _ |> congrArg (fun x => x-A t ω)
  have hU := continuousLocal_original_countable_compensation P F _ M A hu hA
    X C hi hxc hx0 hcc hc0 heA heU
  exact ⟨hM,hA.adapted,hA.continuous_ae,hA.zero_ae,hA.monotone_ae,hU⟩

 theorem continuousLocal_original_intrinsic_iff_actualQV {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    IsSourceContinuousBracket F P M A ↔ IsSourceContinuousQuadraticVariation F P M A :=
  ⟨continuousLocal_intrinsicBracket_actualQV P F M A,
    continuousLocal_original_actualQV_intrinsic P F M A hM⟩

 theorem continuousLocal_original_predictableIntrinsicBracket_exists {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsStronglyPredictable F A ∧ (∀ ω, A 0 ω=0) ∧
      IsSourceContinuousBracket F P M A ∧ IsSourceContinuousQuadraticVariation F P M A := by
  obtain ⟨A,hp,h0,hq,_⟩ := continuousLocal_original_predictableBracketRepresentative_exists P F M hM
  exact ⟨A,hp,h0,continuousLocal_original_actualQV_intrinsic P F M A hM hq,hq⟩

end
end ProSto.Martingales
