import ProSto.Martingales.ContinuousLocalCompletionSourceTransport
import ProSto.Brownian.BrownianNullAugmentedFiltration

/-! Actual preservation under ambient-null-set augmentation. Combining this
with constructed ambient completion supplies an auxiliary complete filtration
without imposing any such condition on the original source filtration. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) {M A : ℝ≥0 → Ω → ℝ}

theorem continuousLocalNullAugmentation_isLocal (hM : IsSourceContinuousLocalMartingale F P M) :
    IsSourceContinuousLocalMartingale (brownianNullAugmentedFiltration P F) P M := by
  rcases hM with ⟨hm,hc,L,hL⟩
  let La : SourceContinuousLocalizingSequence (brownianNullAugmentedFiltration P F) P := {
    time := L.time
    stopping := fun n t => brownianNullAugmentedFiltration_base_le P F t _ (L.stopping n t)
    monotone_ae := L.monotone_ae
    diverges_ae := L.diverges_ae }
  refine ⟨fun t => (hm t).mono (brownianNullAugmentedFiltration_base_le P F t),hc,La,?_⟩
  intro n
  exact brownianNullAugmentedFiltration_martingale P F _ (hL n)

theorem continuousLocalNullAugmentation_intrinsicBracket (hA : IsSourceContinuousBracket F P M A) :
    IsSourceContinuousBracket (brownianNullAugmentedFiltration P F) P M A := by
  exact ⟨continuousLocalNullAugmentation_isLocal P F hA.local_martingale,
    fun t => (hA.adapted t).mono (brownianNullAugmentedFiltration_base_le P F t),
    hA.continuous_ae,hA.zero_ae,hA.monotone_ae,
    continuousLocalNullAugmentation_isLocal P F hA.compensated_local⟩

omit [IsProbabilityMeasure P] in
theorem continuousLocalNullAugmentation_quadraticVariation
    (hA : IsSourceContinuousQuadraticVariation F P M A) :
    IsSourceContinuousQuadraticVariation (brownianNullAugmentedFiltration P F) P M A := by
  exact ⟨fun t => (hA.adapted t).mono (brownianNullAugmentedFiltration_base_le P F t),
    hA.continuous_ae,hA.zero_ae,hA.monotone_ae,hA.mesh_limit⟩

/-- The auxiliary filtration is a construction, not a source assumption. -/
def continuousLocalCompletedAugmentedFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) :=
  brownianNullAugmentedFiltration P.completion (continuousLocalCompletionFiltration P F)

omit [IsProbabilityMeasure P] in
theorem continuousLocalCompletedAugmentedFiltration_complete :
    BrownianCompleteFiltration P.completion (continuousLocalCompletedAugmentedFiltration P F) := by
  exact brownianNullAugmentedFiltration_complete P.completion (continuousLocalCompletionFiltration P F)

theorem continuousLocalCompletedAugmentation_isLocal (hM : IsSourceContinuousLocalMartingale F P M) :
    IsSourceContinuousLocalMartingale (continuousLocalCompletedAugmentedFiltration P F) P.completion
      (fun t (ω : NullMeasurableSpace Ω P) => M t ω) := by
  letI : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  exact continuousLocalNullAugmentation_isLocal P.completion (continuousLocalCompletionFiltration P F)
    (continuousLocalCompletion_isLocal P F hM)

end
end ProSto.Martingales
