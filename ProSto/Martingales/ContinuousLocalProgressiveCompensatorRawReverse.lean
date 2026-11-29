import ProSto.Martingales.ContinuousLocalOriginalProgressiveCompensation
import ProSto.Martingales.ContinuousLocalCompletedGlobalQuadraticPair
import ProSto.Martingales.ContinuousLocalQuadraticCenteredPathTransport

/-! A labelled qualified fixed-raw-clock reverse: the actual compensated
coordinate is progressive. This extra raw-measurability premise is explicit
and is not added to the unrestricted original source theorem. The arbitrary
fixed-raw-clock reverse remains separate. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_progressiveCompensator_actualQV_intrinsic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M)
    (hA : IsSourceContinuousQuadraticVariation F P M A)
    (hu : IsStronglyProgressive F (fun t ω => (M t ω-M 0 ω)^2-A t ω)) :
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
  have hU := continuousLocal_original_progressive_compensation P F _ M A hu hA
    X C hi hxc hx0 hcc hc0 heA heU
  exact ⟨hM,hA.adapted,hA.continuous_ae,hA.zero_ae,hA.monotone_ae,hU⟩

 theorem continuousLocal_progressivePair_actualQV_intrinsic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M)
    (hA : IsSourceContinuousQuadraticVariation F P M A)
    (hMp : IsStronglyProgressive F M) (hAp : IsStronglyProgressive F A) :
    IsSourceContinuousBracket F P M A := by
  have h0 : IsStronglyProgressive F (fun _ ω => M 0 ω) := fun t =>
    ((hM.1 0).mono (F.mono bot_le)).comp_measurable measurable_snd
  have hp := hMp.sub h0
  apply continuousLocal_progressiveCompensator_actualQV_intrinsic P F M A hM hA
  simpa only [pow_two] using (hp.mul hp).sub hAp

 theorem continuousLocal_rawContinuous_actualQV_intrinsic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M)
    (hA : IsSourceContinuousQuadraticVariation F P M A)
    (hcM : ∀ ω, Continuous (fun t => M t ω)) (hcA : ∀ ω, Continuous (fun t => A t ω)) :
    IsSourceContinuousBracket F P M A :=
  continuousLocal_progressivePair_actualQV_intrinsic P F M A hM hA
    (hM.1.isStronglyProgressive_of_continuous hcM) (hA.adapted.isStronglyProgressive_of_continuous hcA)

end
end ProSto.Martingales
