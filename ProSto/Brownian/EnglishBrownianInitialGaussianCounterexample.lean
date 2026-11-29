import ProSto.Brownian.EnglishBrownianInitialTransport
import ProSto.Brownian.EnglishBrownianInitialModels
import ProSto.Gaussian.RademacherSourceRemarks

/-! Genuine non-Gaussian initial value independent of the centered Wiener
process. It even satisfies the stronger French definition, so neither source
allows an unqualified Gaussian-process conclusion without centering. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

abbrev EnglishNonGaussianStartSpace := ℝ × BrownianSourceVectorSample 1

def englishNonGaussianStartLaw : Measure EnglishNonGaussianStartSpace :=
  (ProSto.Gaussian.rademacherSourceLaw 1).prod (brownianSourceVectorProbability 1)

instance englishNonGaussianStartLaw_probability : IsProbabilityMeasure englishNonGaussianStartLaw := by
  unfold englishNonGaussianStartLaw
  infer_instance

def englishNonGaussianStart (t : ℝ≥0) (p : EnglishNonGaussianStartSpace) : Fin 1 → ℝ :=
  sourceCenteredProcess (brownianSourceVectorModel 1) t p.2 + fun _ => p.1

theorem englishNonGaussianStart_initial (p : EnglishNonGaussianStartSpace) :
    englishNonGaussianStart 0 p = fun _ => p.1 := by
  simp [englishNonGaussianStart,sourceCenteredProcess]

theorem englishNonGaussianStart_centered (t : ℝ≥0) (p : EnglishNonGaussianStartSpace) :
    sourceCenteredProcess englishNonGaussianStart t p =
      sourceCenteredProcess (brownianSourceVectorModel 1) t p.2 := by
  rw [sourceCenteredProcess,englishNonGaussianStart_initial]
  exact add_sub_cancel_right _ _

theorem englishNonGaussianStart_isEnglish :
    IsEnglishSourceBrownian 1 englishNonGaussianStartLaw englishNonGaussianStart := by
  have h := (englishBrownian_actual_vector_model 1).center.comp_measurePreserving
    (Prod.snd : EnglishNonGaussianStartSpace → BrownianSourceVectorSample 1)
    (show MeasurePreserving Prod.snd englishNonGaussianStartLaw (brownianSourceVectorProbability 1)
      from measurePreserving_snd)
  exact h.add_random_start (fun p _ => p.1) (Measurable.of_eval (fun _ => measurable_fst))

theorem englishNonGaussianStart_initial_independent :
    SourceInitialCenteredIndependent englishNonGaussianStartLaw englishNonGaussianStart := by
  intro n u
  have hm : Measurable (fun ω (i : Fin n) => sourceCenteredProcess (brownianSourceVectorModel 1) (u i) ω) :=
    Measurable.of_eval (fun i => (brownianSourceVectorModel_measurable 1 (u i)).sub
      (brownianSourceVectorModel_measurable 1 0))
  have hh := indepFun_prod (μ := ProSto.Gaussian.rademacherSourceLaw 1)
    (ν := brownianSourceVectorProbability 1)
    (X := fun x : ℝ => fun _ : Fin 1 => x) (Y := fun ω (i : Fin n) =>
      sourceCenteredProcess (brownianSourceVectorModel 1) (u i) ω)
    (Measurable.of_eval (fun _ => measurable_id)) hm
  convert hh using 1
  · funext p
    exact englishNonGaussianStart_initial p
  · funext p i
    exact englishNonGaussianStart_centered (u i) p
  · rfl

theorem englishNonGaussianStart_isFrench :
    IsFrenchSourceBrownian 1 englishNonGaussianStartLaw englishNonGaussianStart :=
  ⟨englishNonGaussianStart_isEnglish, englishNonGaussianStart_initial_independent⟩

theorem englishNonGaussianStart_initial_law :
    HasLaw (fun p => englishNonGaussianStart 0 p 0) (ProSto.Gaussian.rademacherSourceLaw 1)
      englishNonGaussianStartLaw := by
  simpa only [englishNonGaussianStart_initial] using
    (show MeasurePreserving (Prod.fst : EnglishNonGaussianStartSpace → ℝ)
      englishNonGaussianStartLaw (ProSto.Gaussian.rademacherSourceLaw 1) from
        measurePreserving_fst).hasLaw

theorem englishNonGaussianStart_notGaussianProcess :
    ¬ IsGaussianProcess englishNonGaussianStart englishNonGaussianStartLaw := by
  intro h
  have hg := ((h.hasGaussianLaw_eval 0).eval (0 : Fin 1)).isGaussian_map
  rw [englishNonGaussianStart_initial_law.map_eq] at hg
  exact ProSto.Gaussian.rademacherSourceLaw_not_gaussian 1 (by norm_num) hg

theorem englishBrownian_gaussianity_source_counterexample :
    IsFrenchSourceBrownian 1 englishNonGaussianStartLaw englishNonGaussianStart ∧
    IsEnglishSourceBrownian 1 englishNonGaussianStartLaw englishNonGaussianStart ∧
    ¬ IsGaussianProcess englishNonGaussianStart englishNonGaussianStartLaw ∧
    IsGaussianProcess (sourceCenteredProcess englishNonGaussianStart) englishNonGaussianStartLaw :=
  ⟨englishNonGaussianStart_isFrench,englishNonGaussianStart_isEnglish,
    englishNonGaussianStart_notGaussianProcess,englishNonGaussianStart_isEnglish.center_isGaussianProcess⟩
end ProSto.Brownian
