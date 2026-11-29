import ProSto.Brownian.BrownianScalarExponentialMartingale
import ProSto.Brownian.BrownianNullAugmentedFiltration
import ProSto.Brownian.BmStrongMarkovAECompanion

/-! Derive the filtered Fin1 Brownian hypotheses on the actual null-augmented
natural filtration, preparing the source hitting-time reflection argument. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

lemma brownianNullAugmentedField_indep_right {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (m₁ m₂ : MeasurableSpace Ω) (hi : Indep m₁ m₂ P) :
    Indep m₁ (@brownianNullAugmentedField Ω mΩ P m₂) P := by
  apply (Indep_iff _ _ P).mpr
  intro A E hA hE
  obtain ⟨_, D, hD, hED⟩ := hE
  have hInter : A ∩ E =ᵐ[P] A ∩ D := by
    filter_upwards [hED] with ω hω
    simp only [mem_inter_iff, hω]
  rw [measure_congr hInter, measure_congr hED]
  exact (Indep_iff _ _ P).mp hi A D hA hD

/-- The original scalar Brownian assumptions imply the accepted vector
strong-Markov interface on its completed natural filtration. -/
theorem scalarBrownian_finOne_completed_filtered {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    IsSourceFilteredBrownian 1 P
      (brownianNullAugmentedFiltration P (scalarBrownianNaturalFiltration B hm))
      (fun t ω (_ : Fin 1) => B t ω) := by
  have hh := scalarBrownian_finOne_filtered hB hm
  refine ⟨?_, hh.continuous_ae, ?_, hh.increment_law, ?_⟩
  · intro t
    exact (hh.adapted t).mono (brownianNullAugmentedFiltration_base_le P _ t) le_rfl
  · filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    ext i
    exact hω
  · intro s t hst
    exact brownianNullAugmentedField_indep_right P _ _ (hh.increment_indep s t hst)
end ProSto.Brownian
