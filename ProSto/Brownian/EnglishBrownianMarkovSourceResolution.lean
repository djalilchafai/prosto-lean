import ProSto.Brownian.EnglishBrownianMarkovReadings
import ProSto.Brownian.EnglishBrownianMarkovFrenchCompanion
import ProSto.Brownian.EnglishBrownianMarkovWeakCompanion

/-! Brownian clauses of English255–265 and978–981 versus French263–274
and994–997. Independent stationary Gaussian increments are retained exactly.
The Markov-subclass inference is false for the weak English definition:
the constructed model fails general (even time-inhomogeneous) Markov, the
Brownian transition representation, and independence of the shifted future.
The French companion keeps precisely its printed initial-independence clause.
The shared Poisson-process sentence and stopping-time strong Markov theorem
are separate source obligations, not asserted by this packet. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem IsEnglishSourceBrownian.literal_levy_increment_clauses
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsEnglishSourceBrownian d P B) :
    (∀ n : ℕ, ∀ u : Fin (n+1) → ℝ≥0, u 0=0 → StrictMono u →
      iIndepFun (fun i : Fin n => fun ω => B (u i.succ) ω-B (u i.castSucc) ω) P) ∧
    (∀ s t : ℝ≥0, s≤t → HasLaw (fun ω => B t ω-B s ω) (sourceBrownianGaussian d (t-s)) P) :=
  ⟨hB.independent,hB.increment_law⟩

theorem english_brownian_markov_levy_source_counterexample :
    IsEnglishSourceBrownian 1 (brownianSourceVectorProbability 1) englishBrownianNonMarkov ∧
    ¬ SourceNaturalBoundedTestMarkov (brownianSourceVectorProbability 1) englishBrownianNonMarkov
      englishBrownianNonMarkov_isEnglish.measurable ∧
    ¬ SourceNaturalBrownianTransition (brownianSourceVectorProbability 1) englishBrownianNonMarkov
      englishBrownianNonMarkov_isEnglish.measurable ∧
    (∀ T : ℝ≥0, IsFrenchSourceBrownian 1 (brownianSourceVectorProbability 1)
      (sourceShiftedBrownian englishBrownianNonMarkov T)) ∧
    ¬ SourceNaturalWeakMarkov (brownianSourceVectorProbability 1) englishBrownianNonMarkov
      englishBrownianNonMarkov_isEnglish.measurable :=
  ⟨englishBrownianNonMarkov_isEnglish,englishBrownianNonMarkov_not_natural_markov,
    englishBrownianNonMarkov_not_Brownian_transition,
    englishBrownianNonMarkov_isEnglish.shift_isFrench,englishBrownianNonMarkov_not_weak_markov⟩

theorem french_brownian_markov_levy_source_companion
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsFrenchSourceBrownian d P B) :
    SourceNaturalBrownianTransition P B hB.measurable ∧
    SourceNaturalBoundedTestMarkov P B hB.measurable ∧
    SourceNaturalWeakMarkov P B hB.measurable :=
  ⟨hB.natural_Brownian_transition,hB.natural_general_markov,hB.natural_weak_markov⟩

theorem englishBrownianNonMarkov_notFrench :
    ¬ IsFrenchSourceBrownian 1 (brownianSourceVectorProbability 1) englishBrownianNonMarkov := by
  intro hB
  exact englishBrownianNonMarkov_not_natural_markov hB.natural_general_markov

end ProSto.Brownian
