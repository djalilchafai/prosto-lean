import ProSto.Brownian.BrownianMeasureCompletion
import ProSto.Brownian.BrownianCompletedScalarStrongMarkov

/-! Completion of the constructed auxiliary filtered Brownian space. The
final iid LIL retains the original probability model: completion is confined
to its explicitly constructed auxiliary embedding space.
-/

open MeasureTheory ProbabilityTheory ProSto.Brownian
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Basics

def iidRealLILCompleteFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) where
  seq t := F t
  mono' _ _ h := F.mono h
  le' t A hA := ((F.le t) A hA).nullMeasurableSet

theorem iidRealLIL_completed_filtered_Brownian {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hB : IsSourceFilteredBrownian d P F B) :
    @IsSourceFilteredBrownian (NullMeasurableSpace Ω P) inferInstance d P.completion
      (iidRealLILCompleteFiltration P F) B := by
  refine ⟨hB.adapted, hB.continuous_ae, hB.zero_ae, ?_, ?_⟩
  · intro s t hst
    exact (hB.increment_law s t hst).comp (brownian_completion_identity_measurePreserving P).hasLaw
  · intro s t hst
    exact hB.increment_indep s t hst

theorem iidRealLIL_completed_augmented_filtered_Brownian {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hB : IsSourceFilteredBrownian d P F B) :
    @IsSourceFilteredBrownian (NullMeasurableSpace Ω P) inferInstance d P.completion
      (brownianNullAugmentedFiltration P.completion (iidRealLILCompleteFiltration P F)) B := by
  letI := brownian_completion_isProbability P
  let G := iidRealLILCompleteFiltration P F
  have hh := iidRealLIL_completed_filtered_Brownian P F B hB
  refine ⟨?_, hh.continuous_ae, hh.zero_ae, hh.increment_law, ?_⟩
  · intro t
    exact (hh.adapted t).mono
      (brownianNullAugmentedFiltration_base_le P.completion G t) le_rfl
  · intro s t hst
    exact brownianNullAugmentedField_indep_right P.completion _ _ (hh.increment_indep s t hst)

end ProSto.Basics
