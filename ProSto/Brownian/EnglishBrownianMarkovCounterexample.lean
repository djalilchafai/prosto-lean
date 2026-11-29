import ProSto.Brownian.EnglishBrownianMarkovDefinitions
import ProSto.Brownian.EnglishBrownianMarkovModel

/-! Genuine failure of the general natural-filtration Markov property,
not merely failure of a specified Brownian transition kernel. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem englishBrownianNonMarkov_arctan_past :
    (brownianSourceVectorProbability 1)[(fun ω => englishMarkovArctanTest
      (englishBrownianNonMarkov 2 ω)) |
        Filtration.natural englishBrownianNonMarkov
          (fun t => (englishBrownianNonMarkov_isEnglish.measurable t).stronglyMeasurable) 1] =
      fun ω => englishMarkovArctanTest (englishBrownianNonMarkov 2 ω) := by
  let F := Filtration.natural englishBrownianNonMarkov
    (fun t => (englishBrownianNonMarkov_isEnglish.measurable t).stronglyMeasurable)
  have hm := englishBrownianNonMarkov_isEnglish.measurable
  have hp0 : Measurable[F 1] (englishBrownianNonMarkov 0) :=
    ((Filtration.stronglyAdapted_natural (fun t => (hm t).stronglyMeasurable) 0).measurable).mono
      (F.mono (by norm_num : (0 : ℝ≥0)≤1)) le_rfl
  have he : (fun ω => englishMarkovArctanTest (englishBrownianNonMarkov 2 ω)) =
      (fun ω => Real.arctan (-englishBrownianNonMarkov 0 ω 0)) := by
    funext ω
    rw [englishBrownianNonMarkov_future_from_initial]
    rfl
  have hp : StronglyMeasurable[F 1] (fun ω =>
      englishMarkovArctanTest (englishBrownianNonMarkov 2 ω)) := by
    rw [he]
    exact (Real.continuous_arctan.measurable.comp
      (((measurable_pi_apply (0 : Fin 1)).comp hp0).neg)).stronglyMeasurable
  have hi : Integrable (fun ω => englishMarkovArctanTest (englishBrownianNonMarkov 2 ω))
      (brownianSourceVectorProbability 1) := by
    apply Integrable.mono' (integrable_const (Real.pi/2))
    · exact (englishMarkovArctanTest_measurable.comp (hm 2)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ω => englishMarkovArctanTest_bound _
  exact condExp_of_stronglyMeasurable (F.le 1) hp hi

theorem englishBrownianNonMarkov_arctan_current :
    (brownianSourceVectorProbability 1)[(fun ω => englishMarkovArctanTest
      (englishBrownianNonMarkov 2 ω)) | sourceMarkovCurrentSigma englishBrownianNonMarkov 1]
      =ᵐ[brownianSourceVectorProbability 1] fun _ =>
        ∫ ω, englishMarkovArctanTest (englishBrownianNonMarkov 2 ω) ∂brownianSourceVectorProbability 1 := by
  have hm := englishBrownianNonMarkov_isEnglish.measurable
  have hY : Measurable (fun ω => englishBrownianNonMarkov 2 ω 0) :=
    (measurable_pi_apply (0 : Fin 1)).comp (hm 2)
  have hs : StronglyMeasurable[MeasurableSpace.comap
      (fun ω => englishBrownianNonMarkov 2 ω 0) inferInstance]
      (fun ω => Real.arctan (englishBrownianNonMarkov 2 ω 0)) :=
    (Real.continuous_arctan.measurable.comp (comap_measurable _)).stronglyMeasurable
  exact condExp_indep_eq hY.comap_le (hm 1).comap_le hs
    englishBrownianNonMarkov_current_future_independent.symm

theorem englishBrownianNonMarkov_arctan_markov_equality_false :
    ¬ ((brownianSourceVectorProbability 1)[(fun ω => englishMarkovArctanTest
      (englishBrownianNonMarkov 2 ω)) |
        Filtration.natural englishBrownianNonMarkov
          (fun t => (englishBrownianNonMarkov_isEnglish.measurable t).stronglyMeasurable) 1]
      =ᵐ[brownianSourceVectorProbability 1]
        (brownianSourceVectorProbability 1)[(fun ω => englishMarkovArctanTest
          (englishBrownianNonMarkov 2 ω)) | sourceMarkovCurrentSigma englishBrownianNonMarkov 1]) := by
  intro h
  rw [englishBrownianNonMarkov_arctan_past] at h
  have he := h.trans englishBrownianNonMarkov_arctan_current
  have hconst : (fun ω => englishBrownianNonMarkov 2 ω 0) =ᵐ[brownianSourceVectorProbability 1]
      fun _ => Real.tan (∫ ω, englishMarkovArctanTest (englishBrownianNonMarkov 2 ω)
        ∂brownianSourceVectorProbability 1) := by
    filter_upwards [he] with ω hω
    have hh := congrArg Real.tan hω
    simpa only [englishMarkovArctanTest,Real.tan_arctan] using hh
  have hv := variance_congr hconst
  rw [englishBrownianNonMarkov_future_variance,
    variance_eq_integral aemeasurable_const] at hv
  simp at hv

theorem englishBrownianNonMarkov_not_natural_markov :
    ¬ SourceNaturalBoundedTestMarkov (brownianSourceVectorProbability 1) englishBrownianNonMarkov
      englishBrownianNonMarkov_isEnglish.measurable := by
  intro hM
  exact englishBrownianNonMarkov_arctan_markov_equality_false
    (hM 1 2 (by norm_num) englishMarkovArctanTest englishMarkovArctanTest_measurable
      (Real.pi/2) englishMarkovArctanTest_bound)

/-- The actual original probability model satisfies every weak-English BM
clause and fails the general Markov equality, even allowing arbitrary
inhomogeneous transition laws. -/
theorem englishBrownian_general_markov_source_counterexample :
    IsEnglishSourceBrownian 1 (brownianSourceVectorProbability 1) englishBrownianNonMarkov ∧
    ¬ SourceNaturalBoundedTestMarkov (brownianSourceVectorProbability 1) englishBrownianNonMarkov
      englishBrownianNonMarkov_isEnglish.measurable :=
  ⟨englishBrownianNonMarkov_isEnglish,englishBrownianNonMarkov_not_natural_markov⟩

end ProSto.Brownian
