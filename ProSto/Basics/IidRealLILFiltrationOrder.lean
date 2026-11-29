import ProSto.Basics.IidRealLILCompletedFiltered

/-! Order of the actual prefix, completed and null-augmented filtrations,
and of their literal stopping sigma algebras. No equality of raw filtrations
under an AE modification is used.
-/

open MeasureTheory ProbabilityTheory Set ProSto.Brownian ProSto.Poisson
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_augmented_field_mono {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (m₁ m₂ : MeasurableSpace Ω) (h : m₁ ≤ m₂) :
    @brownianNullAugmentedField Ω mΩ P m₁ ≤ @brownianNullAugmentedField Ω mΩ P m₂ := by
  intro A hA
  obtain ⟨hAm, E, hE, hAE⟩ := hA
  exact ⟨hAm, E, h _ hE, hAE⟩

theorem iidRealLIL_augmented_filtration_mono {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F G : Filtration ℝ≥0 mΩ) (h : ∀ t, F t ≤ G t) (t : ℝ≥0) :
    brownianNullAugmentedFiltration P F t ≤ brownianNullAugmentedFiltration P G t :=
  iidRealLIL_augmented_field_mono P _ _ (h t)

theorem iidRealLIL_completed_filtration_mono {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F G : Filtration ℝ≥0 mΩ) (h : ∀ t, F t ≤ G t) (t : ℝ≥0) :
    iidRealLILCompleteFiltration P F t ≤ iidRealLILCompleteFiltration P G t := h t

theorem iidRealLIL_stoppingSigma_mono {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F G : Filtration ℝ≥0 mΩ) (h : ∀ t, F t ≤ G t)
    (T : Ω → ℝ≥0∞) (hTF : IsStoppingTime F T) (hTG : IsStoppingTime G T) :
    @sourcePoissonStoppingSigma Ω mΩ F T hTF ≤ @sourcePoissonStoppingSigma Ω mΩ G T hTG := by
  intro A hA
  exact ⟨hA.1, fun t => h t _ (hA.2 t)⟩

theorem iidRealLIL_initial_le_stoppingSigma {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) :
    F 0 ≤ @sourcePoissonStoppingSigma Ω mΩ F T hT := by
  intro A hA
  refine ⟨F.le 0 _ hA, fun t => ?_⟩
  exact (F.mono (show (0 : ℝ≥0) ≤ t from bot_le) _ hA).inter (hT t)

end ProSto.Basics
