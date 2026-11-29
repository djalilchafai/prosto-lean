import ProSto.Brownian.EnglishBrownianContinuitySourceResolution
import ProSto.Brownian.EnglishBrownianNaturalConverseSourceResolution

/-! The distinct ordinary-Brownian implication at English396–400 (D07atom2).
Bare clauses admit the actual spiked noncontinuous process. If continuity is
inherited from the referenced theorem, the ordinary Brownian implication is
valid. Neither reading is silently substituted for the other. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Brownian

theorem englishBrownianSpiked_not_ordinary_English :
    ¬ IsEnglishSourceBrownian 1 englishBrownianSpikeLaw englishBrownianSpiked :=
  fun h => englishBrownianSpiked_not_ae_continuous h.continuous_ae

theorem englishBrownianSpiked_not_ordinary_French :
    ¬ IsFrenchSourceBrownian 1 englishBrownianSpikeLaw englishBrownianSpiked :=
  fun h => englishBrownianSpiked_not_ordinary_English h.toIsEnglishSourceBrownian

theorem englishFiltered_continuity_inherited_to_ordinary
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hb : IsEnglishFilteredBrownianBare d P F B)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    IsEnglishSourceBrownian d P B ∧ IsFrenchSourceBrownian d P B := by
  have h := englishFilteredBrownian_inherited_continuity_companion hb hc
  exact ⟨h.isEnglishSourceBrownian,h.isFrenchSourceBrownian⟩

theorem englishFiltered_bare_to_ordinary_source_boundary :
    IsProbabilityMeasure englishBrownianSpikeLaw ∧
    IsEnglishFilteredBrownianBare 1 englishBrownianSpikeLaw englishBrownianSpikedNaturalFiltration
      englishBrownianSpiked ∧
    ¬ IsEnglishSourceBrownian 1 englishBrownianSpikeLaw englishBrownianSpiked ∧
    ¬ IsFrenchSourceBrownian 1 englishBrownianSpikeLaw englishBrownianSpiked :=
  ⟨inferInstance,englishBrownianSpiked_natural_bare_filtered,
    englishBrownianSpiked_not_ordinary_English,englishBrownianSpiked_not_ordinary_French⟩

end ProSto.Brownian
