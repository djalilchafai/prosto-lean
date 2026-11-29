import ProSto.Brownian.EnglishBrownianInitialGaussian
import ProSto.Brownian.BmFourierLaplaceFiniteIncrementEquivalence
import ProSto.Brownian.BrownianSourceVectorFiltered

/-! Actual constructed Brownian models satisfying the literal weak English
conditions, including arbitrary measurable anticipative random shifts. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem IsSourceFilteredBrownianFromStart.isEnglishSourceBrownian
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) : IsEnglishSourceBrownian d P B := by
  refine ⟨fun t => (hB.adapted t).mono (F.le _) le_rfl, hB.continuous_ae, ?_, ?_⟩
  · intro n u hu hs
    exact sourceBrownian_filtered_hasIndepIncrements hB n u hs.monotone
  · exact fun s t hst => hB.increment_law_le s t hst

theorem englishBrownian_actual_vector_model (d : ℕ) :
    IsEnglishSourceBrownian d (brownianSourceVectorProbability d) (brownianSourceVectorModel d) := by
  have h := brownian_source_vector_model d
  have hs : IsSourceFilteredBrownianFromStart d (brownianSourceVectorProbability d)
      (brownianSourceVectorFiltration d) (brownianSourceVectorModel d) :=
    ⟨h.adapted,h.continuous_ae,h.increment_law,h.increment_indep⟩
  exact hs.isEnglishSourceBrownian

def englishBrownianAnticipative (d : ℕ) :
    ℝ≥0 → BrownianSourceVectorSample d → Fin d → ℝ :=
  fun t ω => brownianSourceVectorModel d t ω - brownianSourceVectorModel d 1 ω

theorem englishBrownianAnticipative_isEnglish (d : ℕ) :
    IsEnglishSourceBrownian d (brownianSourceVectorProbability d) (englishBrownianAnticipative d) := by
  have h := (englishBrownian_actual_vector_model d).add_random_start
    (fun ω => -brownianSourceVectorModel d 1 ω) (brownianSourceVectorModel_measurable d 1).neg
  have he : englishBrownianAnticipative d =
      (fun t ω => brownianSourceVectorModel d t ω + -brownianSourceVectorModel d 1 ω) := by
    funext t ω
    exact sub_eq_add_neg _ _
  rw [he]
  exact h

theorem englishBrownianAnticipative_time_one (d : ℕ) (ω : BrownianSourceVectorSample d) :
    englishBrownianAnticipative d 1 ω = 0 := sub_self _

end ProSto.Brownian
