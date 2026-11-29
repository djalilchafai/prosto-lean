import ProSto.Brownian.EnglishBrownianInitialIndependenceCounterexample
import ProSto.Brownian.EnglishBrownianInitialNonGaussianMarginals

/-! Source resolution for English bm initial-value/Gaussianity differences
D02/D03/D06: English116–143/225–226 versus French118–148/233–234.
The weak-English centering equivalence is true as written with the weak
English definition. The omitted French independence clause must be kept
separate. Only the centered process is necessarily Gaussian. Natural-past
and conditional-heat assertions are separate and not certified here. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem IsEnglishSourceBrownian.isFrench_of_deterministic_initial
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsEnglishSourceBrownian d P B)
    (a : Fin d → ℝ) (ha : ∀ᵐ ω ∂P, B 0 ω = a) : IsFrenchSourceBrownian d P B := by
  refine ⟨hB, ?_⟩
  intro n u
  exact (indepFun_const_left a (fun ω i => sourceCenteredProcess B (u i) ω)).congr (ha.mono (fun _ h => h.symm)) .rfl

theorem english_french_brownian_zero_dimension
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → Fin 0 → ℝ) :
    IsEnglishSourceBrownian 0 P B ↔ IsFrenchSourceBrownian 0 P B := by
  constructor
  · intro h
    exact h.isFrench_of_deterministic_initial 0 (Filter.Eventually.of_forall
      (fun ω => Subsingleton.elim _ _))
  · exact fun h => h.toIsEnglishSourceBrownian

theorem english_french_brownian_initial_source_resolution
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀ t, Measurable (B t)) :
    (IsEnglishSourceBrownian d P B ↔
      IsEnglishSourceBrownian d P (sourceCenteredProcess B) ∧
      (∀ ω, sourceCenteredProcess B 0 ω = 0)) ∧
    (IsFrenchSourceBrownian d P B ↔
      IsFrenchSourceBrownian d P (sourceCenteredProcess B) ∧
      (∀ ω, sourceCenteredProcess B 0 ω = 0) ∧ SourceInitialCenteredIndependent P B) ∧
    (IsEnglishSourceBrownian d P B → IsGaussianProcess (sourceCenteredProcess B) P) :=
  ⟨englishBrownian_centering_iff B hm, frenchBrownian_strong_centering_iff B hm,
    fun h => h.center_isGaussianProcess⟩

theorem english_brownian_initial_false_readings_source_countermodels :
    (IsEnglishSourceBrownian 1 (brownianSourceVectorProbability 1) (englishBrownianAnticipative 1) ∧
      ¬ IsFrenchSourceBrownian 1 (brownianSourceVectorProbability 1) (englishBrownianAnticipative 1)) ∧
    (IsFrenchSourceBrownian 1 englishNonGaussianStartLaw englishNonGaussianStart ∧
      ¬ IsGaussianProcess englishNonGaussianStart englishNonGaussianStartLaw ∧
      ∀ t, ¬ HasGaussianLaw (fun p => englishNonGaussianStart t p 0) englishNonGaussianStartLaw) :=
  ⟨⟨englishBrownianAnticipative_isEnglish 1,englishBrownianAnticipative_notFrench 1 0⟩,
    englishNonGaussianStart_isFrench,englishNonGaussianStart_notGaussianProcess,
    englishNonGaussianStart_marginal_notGaussian⟩
end ProSto.Brownian
