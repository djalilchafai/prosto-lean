import ProSto.Brownian.EnglishBrownianInitialSourceResolution

/-! An actual boundary for English time-inversion wording without zero start.
English402–406/D08atomic2 versus French414–419. A deterministic nonzero start
already destroys the time-inverted centered increment law. This countermodel
alone does not close the general-dimensional zero-start time-inversion proof. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def englishDeterministicNonzeroStart (t : ℝ≥0) (ω : BrownianSourceVectorSample 1) : Fin 1 → ℝ :=
  brownianSourceVectorModel 1 t ω + 1

def englishNonzeroStartInverted (t : ℝ≥0) (ω : BrownianSourceVectorSample 1) : Fin 1 → ℝ :=
  (t : ℝ) • englishDeterministicNonzeroStart t⁻¹ ω

theorem englishDeterministicNonzeroStart_isEnglish :
    IsEnglishSourceBrownian 1 (brownianSourceVectorProbability 1) englishDeterministicNonzeroStart :=
  (englishBrownian_actual_vector_model 1).add_random_start (fun _ => 1) measurable_const

theorem englishDeterministicNonzeroStart_initial :
    ∀ᵐ ω ∂brownianSourceVectorProbability 1, englishDeterministicNonzeroStart 0 ω = 1 := by
  filter_upwards [brownianSourceVectorModel_zero_ae 1] with ω hω
  simp [englishDeterministicNonzeroStart,hω]

theorem englishDeterministicNonzeroStart_isFrench :
    IsFrenchSourceBrownian 1 (brownianSourceVectorProbability 1) englishDeterministicNonzeroStart :=
  englishDeterministicNonzeroStart_isEnglish.isFrench_of_deterministic_initial 1
    englishDeterministicNonzeroStart_initial

theorem englishNonzeroStartInverted_zero (ω : BrownianSourceVectorSample 1) :
    englishNonzeroStartInverted 0 ω = 0 := by simp [englishNonzeroStartInverted]

theorem englishNonzeroStartInverted_one (ω : BrownianSourceVectorSample 1) :
    englishNonzeroStartInverted 1 ω = englishDeterministicNonzeroStart 1 ω := by
  simp [englishNonzeroStartInverted]

theorem englishNonzeroStartInverted_time_one_mean :
    (∫ ω, englishNonzeroStartInverted 1 ω 0 ∂brownianSourceVectorProbability 1) = 1 := by
  have hl : HasLaw (fun ω => brownianSourceVectorModel 1 1 ω 0) (gaussianReal 0 1)
      (brownianSourceVectorProbability 1) :=
    brownianSourceScalarModel_time_one_law.comp
      (measurePreserving_eval (fun _ : Fin 1 => preBrownianNormalProduct) 0).hasLaw
  have hi := hl.hasGaussianLaw.memLp_two.integrable (by norm_num)
  simp only [englishNonzeroStartInverted_one,englishDeterministicNonzeroStart,Pi.add_apply,Pi.one_apply]
  rw [integral_add hi (integrable_const 1),hl.integral_eq,integral_id_gaussianReal]
  simp

theorem englishNonzeroStartInverted_notEnglish :
    ¬ IsEnglishSourceBrownian 1 (brownianSourceVectorProbability 1) englishNonzeroStartInverted := by
  intro h
  have hl := h.increment_law 0 1 (by norm_num)
  have he : HasLaw (fun x : Fin 1 → ℝ => x 0) (gaussianReal 0 1) (sourceBrownianGaussian 1 1) :=
    (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).hasLaw
  have hh := he.comp (show HasLaw (fun ω => englishNonzeroStartInverted 1 ω-
      englishNonzeroStartInverted 0 ω) (sourceBrownianGaussian 1 1)
      (brownianSourceVectorProbability 1) by simpa using hl)
  have hi := hh.integral_eq
  simp only [englishNonzeroStartInverted_zero,sub_zero,Function.comp_apply,
    integral_id_gaussianReal] at hi
  rw [englishNonzeroStartInverted_time_one_mean] at hi
  norm_num at hi

theorem english_time_inversion_nonzero_initial_source_counterexample :
    IsFrenchSourceBrownian 1 (brownianSourceVectorProbability 1) englishDeterministicNonzeroStart ∧
    IsEnglishSourceBrownian 1 (brownianSourceVectorProbability 1) englishDeterministicNonzeroStart ∧
    (∀ᵐ ω ∂brownianSourceVectorProbability 1, englishDeterministicNonzeroStart 0 ω=1) ∧
    (∀ ω, englishNonzeroStartInverted 0 ω=0) ∧
    (∫ ω, englishNonzeroStartInverted 1 ω 0 ∂brownianSourceVectorProbability 1)=1 ∧
    ¬ IsEnglishSourceBrownian 1 (brownianSourceVectorProbability 1) englishNonzeroStartInverted :=
  ⟨englishDeterministicNonzeroStart_isFrench,englishDeterministicNonzeroStart_isEnglish,
    englishDeterministicNonzeroStart_initial,englishNonzeroStartInverted_zero,
    englishNonzeroStartInverted_time_one_mean,englishNonzeroStartInverted_notEnglish⟩

end ProSto.Brownian
