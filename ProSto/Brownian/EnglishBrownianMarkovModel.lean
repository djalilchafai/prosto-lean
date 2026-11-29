import ProSto.Brownian.EnglishBrownianInitialModels

/-! Actual weak-English Brownian model used to distinguish general Markov
failure from failure of the Brownian transition kernel. No Markov or
conditional-law failure is an input. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def englishBrownianNonMarkov (t : ℝ≥0) (ω : BrownianSourceVectorSample 1) : Fin 1 → ℝ :=
  sourceCenteredProcess (brownianSourceVectorModel 1) t ω -
    (1/2 : ℝ) • sourceCenteredProcess (brownianSourceVectorModel 1) 2 ω

theorem englishBrownianNonMarkov_isEnglish :
    IsEnglishSourceBrownian 1 (brownianSourceVectorProbability 1) englishBrownianNonMarkov := by
  have h := (englishBrownian_actual_vector_model 1).center
  have hh := h.add_random_start
    (fun ω => -((1/2 : ℝ) • sourceCenteredProcess (brownianSourceVectorModel 1) 2 ω))
    (((h.measurable 2).const_smul (1/2 : ℝ)).neg)
  convert hh using 1
  funext t ω
  exact sub_eq_add_neg _ _

theorem englishBrownianNonMarkov_future_from_initial (ω : BrownianSourceVectorSample 1) :
    englishBrownianNonMarkov 2 ω = -englishBrownianNonMarkov 0 ω := by
  ext i
  simp only [englishBrownianNonMarkov,sourceCenteredProcess,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Pi.neg_apply]
  ring

theorem englishBrownianNonMarkov_scalar_ae (t : ℝ≥0) :
    (fun ω => englishBrownianNonMarkov t ω 0) =ᵐ[brownianSourceVectorProbability 1]
      fun ω => brownianSourceVectorModel 1 t ω 0 - (1/2 : ℝ)*brownianSourceVectorModel 1 2 ω 0 := by
  filter_upwards [brownianSourceVectorModel_zero_ae 1] with ω hω
  simp [englishBrownianNonMarkov,sourceCenteredProcess,hω]

private theorem englishBrownianNonMarkov_raw_current_future_independent :
    IndepFun (fun ω => brownianSourceVectorModel 1 1 ω 0 - (1/2 : ℝ)*brownianSourceVectorModel 1 2 ω 0)
      (fun ω => (1/2 : ℝ)*brownianSourceVectorModel 1 2 ω 0)
      (brownianSourceVectorProbability 1) := by
  let X := fun ω => brownianSourceVectorModel 1 1 ω 0
  let Y := fun ω => brownianSourceVectorModel 1 2 ω 0
  have hg := (brownianSourceVectorModel_jointGaussian 1).hasGaussianLaw_prodMk
    (s := ((0 : Fin 1), (1 : ℝ≥0))) (t := ((0 : Fin 1), (2 : ℝ≥0)))
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    { toFun p := (p.1-(1/2 : ℝ)*p.2,(1/2 : ℝ)*p.2)
      map_add' p q := by ext <;> simp <;> ring
      map_smul' c p := by ext <;> simp [smul_eq_mul] <;> ring }
  have hpair : HasGaussianLaw (fun ω => (X ω-(1/2 : ℝ)*Y ω,(1/2 : ℝ)*Y ω))
      (brownianSourceVectorProbability 1) := hg.map_fun L
  have hx : MemLp X 2 (brownianSourceVectorProbability 1) := hg.fst.memLp_two
  have hy : MemLp Y 2 (brownianSourceVectorProbability 1) := hg.snd.memLp_two
  apply hpair.indepFun_of_covariance_eq_zero
  change covariance (X-(fun ω => (1/2 : ℝ)*Y ω)) (fun ω => (1/2 : ℝ)*Y ω) _=0
  rw [covariance_sub_left hx (hy.const_mul _) (hy.const_mul _),
    covariance_const_mul_right,covariance_const_mul_left,covariance_const_mul_right]
  have hxy := brownianSourceVectorModel_covariance 1 0 0 1 2
  have hyy := brownianSourceVectorModel_covariance 1 0 0 2 2
  change covariance X Y _ = _ at hxy
  change covariance Y Y _ = _ at hyy
  rw [hxy,hyy]
  norm_num

theorem englishBrownianNonMarkov_current_future_independent :
    IndepFun (englishBrownianNonMarkov 1)
      (fun ω => englishBrownianNonMarkov 2 ω 0) (brownianSourceVectorProbability 1) := by
  have h1 := englishBrownianNonMarkov_scalar_ae 1
  have h2 : (fun ω => englishBrownianNonMarkov 2 ω 0) =ᵐ[brownianSourceVectorProbability 1]
      (fun ω => (1/2 : ℝ)*brownianSourceVectorModel 1 2 ω 0) := by
    filter_upwards [englishBrownianNonMarkov_scalar_ae 2] with ω hω
    rw [hω]
    ring
  have hi := englishBrownianNonMarkov_raw_current_future_independent.congr h1.symm h2.symm
  have hh := hi.comp (Measurable.of_eval (fun _ : Fin 1 => measurable_id)) measurable_id
  convert hh using 1
  · funext ω i
    have he : i=(0 : Fin 1) := Subsingleton.elim _ _
    subst i
    rfl
  · rfl

theorem englishBrownianNonMarkov_future_variance :
    variance (fun ω => englishBrownianNonMarkov 2 ω 0) (brownianSourceVectorProbability 1) = 1/2 := by
  have he : (fun ω => englishBrownianNonMarkov 2 ω 0) =ᵐ[brownianSourceVectorProbability 1]
      (fun ω => (1/2 : ℝ)*brownianSourceVectorModel 1 2 ω 0) := by
    filter_upwards [englishBrownianNonMarkov_scalar_ae 2] with ω hω
    rw [hω]
    ring
  rw [variance_congr he,variance_const_mul]
  have hc := brownianSourceVectorModel_covariance 1 0 0 2 2
  have hm : Measurable (fun ω => brownianSourceVectorModel 1 2 ω 0) :=
    (measurable_pi_apply (0 : Fin 1)).comp (brownianSourceVectorModel_measurable 1 2)
  rw [covariance_self hm.aemeasurable] at hc
  rw [hc]
  norm_num

end ProSto.Brownian
