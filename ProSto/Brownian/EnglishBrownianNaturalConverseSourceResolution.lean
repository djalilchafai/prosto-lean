import ProSto.Brownian.EnglishBrownianNaturalZeroStartCompanion

/-! Labelled resolution of English396–401 versus French409–413. The genuine
weak-English process is naturally adapted but fails natural-past increment
independence, even under an arbitrary-start filtered contract. Corrected
continuous zero-start equivalences are stated separately in the companion.
No full406/time-inversion, weak/strong Markov or heat assertion is claimed. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem englishBrownianAnticipative_not_natural_filtered_fromStart (d : ℕ) (i : Fin d) :
    ¬ IsSourceFilteredBrownianFromStart d (brownianSourceVectorProbability d)
      (englishBrownianNaturalFiltration (englishBrownianAnticipative d)
        (englishBrownianAnticipative_isEnglish d).measurable) (englishBrownianAnticipative d) := by
  intro h
  exact englishBrownianAnticipative_natural_past_increment_failure d i (h.increment_indep 0 1 (by norm_num))

theorem englishBrownianAnticipative_not_natural_filtered (d : ℕ) (i : Fin d) :
    ¬ IsSourceFilteredBrownian d (brownianSourceVectorProbability d)
      (englishBrownianNaturalFiltration (englishBrownianAnticipative d)
        (englishBrownianAnticipative_isEnglish d).measurable) (englishBrownianAnticipative d) := by
  intro h
  exact englishBrownianAnticipative_natural_past_increment_failure d i (h.increment_indep 0 1 (by norm_num))

theorem englishBrownian_natural_converse_source_counterexample :
    IsProbabilityMeasure (brownianSourceVectorProbability 1) ∧
    IsEnglishSourceBrownian 1 (brownianSourceVectorProbability 1) (englishBrownianAnticipative 1) ∧
    (∀ t, Measurable[englishBrownianNaturalFiltration (englishBrownianAnticipative 1)
      (englishBrownianAnticipative_isEnglish 1).measurable t] (englishBrownianAnticipative 1 t)) ∧
    ¬ Indep (MeasurableSpace.comap (fun ω =>
        englishBrownianAnticipative 1 1 ω-englishBrownianAnticipative 1 0 ω) inferInstance)
      (englishBrownianNaturalFiltration (englishBrownianAnticipative 1)
        (englishBrownianAnticipative_isEnglish 1).measurable 0) (brownianSourceVectorProbability 1) ∧
    ¬ IsSourceFilteredBrownianFromStart 1 (brownianSourceVectorProbability 1)
      (englishBrownianNaturalFiltration (englishBrownianAnticipative 1)
        (englishBrownianAnticipative_isEnglish 1).measurable) (englishBrownianAnticipative 1) ∧
    ¬ IsSourceFilteredBrownian 1 (brownianSourceVectorProbability 1)
      (englishBrownianNaturalFiltration (englishBrownianAnticipative 1)
        (englishBrownianAnticipative_isEnglish 1).measurable) (englishBrownianAnticipative 1) :=
  ⟨inferInstance,englishBrownianAnticipative_isEnglish 1,
    englishBrownianNaturalFiltration_adapted _ _,englishBrownianAnticipative_natural_past_increment_failure 1 0,
    englishBrownianAnticipative_not_natural_filtered_fromStart 1 0,
    englishBrownianAnticipative_not_natural_filtered 1 0⟩

end ProSto.Brownian
