import ProSto.Brownian.EnglishBrownianNaturalPastBoundary

/-! Labelled continuous zero-start companion, matching French409–413 and
retaining all hypotheses of the Fourier/Laplace characterization. This is not
the unqualified weak-English converse and does not resolve English's separate
omitted-continuity wording in its filtered definition. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem IsEnglishSourceBrownian.natural_filtered_of_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsEnglishSourceBrownian d P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    IsSourceFilteredBrownian d P (englishBrownianNaturalFiltration B hB.measurable) B := by
  refine ⟨englishBrownianNaturalFiltration_adapted B hB.measurable,hB.continuous_ae,h0,?_,?_⟩
  · exact fun s t hst => hB.increment_law s t hst.le
  · intro s t hst
    exact sourceBrownian_independent_increments_natural P B hB.measurable h0
      hB.hasIndepIncrements hB.increment_law s t hst.le

theorem IsSourceFilteredBrownian.isEnglishSourceBrownian
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownian d P F B) : IsEnglishSourceBrownian d P B :=
  (show IsSourceFilteredBrownianFromStart d P F B from
    ⟨hB.adapted,hB.continuous_ae,hB.increment_law,hB.increment_indep⟩).isEnglishSourceBrownian

theorem IsSourceFilteredBrownian.isFrenchSourceBrownian
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownian d P F B) : IsFrenchSourceBrownian d P B := by
  refine ⟨hB.isEnglishSourceBrownian,?_⟩
  intro n u
  exact (indepFun_const_left 0 (fun ω i => sourceCenteredProcess B (u i) ω)).congr
    (hB.zero_ae.mono (fun _ h => h.symm)) .rfl

theorem englishBrownian_continuous_zero_natural_corrected_iff
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀ t, Measurable (B t))
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    IsEnglishSourceBrownian d P B ↔
      IsSourceFilteredBrownian d P (englishBrownianNaturalFiltration B hm) B := by
  exact ⟨fun h => h.natural_filtered_of_zero h0,fun h => h.isEnglishSourceBrownian⟩

theorem frenchBrownian_zero_natural_iff
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀ t, Measurable (B t))
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    IsFrenchSourceBrownian d P B ↔
      IsSourceFilteredBrownian d P (englishBrownianNaturalFiltration B hm) B := by
  exact ⟨fun h => h.toIsEnglishSourceBrownian.natural_filtered_of_zero h0,
    fun h => h.isFrenchSourceBrownian⟩
end ProSto.Brownian
