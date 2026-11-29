import ProSto.Martingales.ContinuousLocalRawIntrinsicUniqueness
import ProSto.Martingales.ContinuousLocalRawBracketVersion

/-! Every actual original intrinsic bracket has the full source strict-mesh
QV property. Completion and raw versions are genuinely constructed, and
intrinsic uniqueness on that auxiliary domain identifies the actual mesh
clock. No original usualness, completeness, moment or QV premise is added. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_intrinsicBracket_actualQV {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A : ℝ≥0 → Ω → ℝ) (hA : IsSourceContinuousBracket F P M A) :
    IsSourceContinuousQuadraticVariation F P M A := by
  letI : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  obtain ⟨N,C,hNC,hnc,hcc,hc0,hcm,he⟩ := continuousLocal_completed_intrinsic_pair P F hA
  obtain ⟨D,hND,hNQ,hdc,hd0,hdm⟩ := continuousLocal_complete_raw_quadratic_clock_exists
    (continuousLocalCompletedAugmentedFiltration_complete P F) N hNC.local_martingale hnc
  have hCD := continuousLocal_complete_raw_intrinsic_unique
    (continuousLocalCompletedAugmentedFiltration_complete P F) N C D hNC hND hnc hcc hdc hc0 hd0 hcm hdm
  have hNQC := continuousLocal_actualQV_of_indistinguishable hNQ hNC.adapted
    (Eventually.of_forall (fun ω t => rfl)) (hCD.mono (fun ω hω t => (hω t).symm))
  have habase : StronglyAdapted (continuousLocalCompletionFiltration P F)
      (fun t (ω : NullMeasurableSpace Ω P) => A t ω) := hA.adapted
  have haaux : StronglyAdapted (continuousLocalCompletedAugmentedFiltration P F)
      (fun t (ω : NullMeasurableSpace Ω P) => A t ω) := fun t =>
    (habase t).mono (brownianNullAugmentedFiltration_base_le P.completion (continuousLocalCompletionFiltration P F) t)
  have hMA := continuousLocal_actualQV_of_indistinguishable hNQC haaux
    (he.mono (fun ω hω t => (hω t).1.symm)) (he.mono (fun ω hω t => (hω t).2.symm))
  exact ⟨hA.adapted,hA.continuous_ae,hA.zero_ae,hA.monotone_ae,hMA.mesh_limit⟩

 theorem continuousLocal_intrinsicBracket_unique {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A C : ℝ≥0 → Ω → ℝ) (hA : IsSourceContinuousBracket F P M A)
    (hC : IsSourceContinuousBracket F P M C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, A t ω=C t ω :=
  (continuousLocal_intrinsicBracket_actualQV P F M A hA).indistinguishable
    (continuousLocal_intrinsicBracket_actualQV P F M C hC)

end
end ProSto.Martingales
