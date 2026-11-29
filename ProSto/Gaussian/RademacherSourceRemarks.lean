import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! The actual symmetric two-point law in `ch-gaussiennes.tex:381–386`.
It has mean zero and second moment σ², but is non-Gaussian when σ≠0.
The zero-scale boundary remains Dirac. This scalar stage does not yet
assert the full Euclidean dimension-one product/isometry bridge. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Gaussian

def rademacherSourceLaw (σ : ℝ) : Measure ℝ :=
  (1/2 : ℝ≥0∞) • Measure.dirac (-σ) + (1/2 : ℝ≥0∞) • Measure.dirac σ

instance rademacherSourceLaw_probability (σ : ℝ) : IsProbabilityMeasure (rademacherSourceLaw σ) := by
  constructor
  norm_num [rademacherSourceLaw,ENNReal.inv_two_add_inv_two]

theorem rademacherSourceLaw_integral (σ : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂rademacherSourceLaw σ) = (f (-σ)+f σ)/2 := by
  have hm (x : ℝ) : Integrable f ((1/2 : ℝ≥0∞) • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [rademacherSourceLaw, integral_add_measure (hm (-σ)) (hm σ),
    integral_smul_measure,integral_smul_measure]
  simp
  ring

theorem rademacherSourceLaw_mean (σ : ℝ) : (∫ x, x ∂rademacherSourceLaw σ) = 0 := by
  rw [rademacherSourceLaw_integral]
  ring

theorem rademacherSourceLaw_second_moment (σ : ℝ) :
    (∫ x, x^2 ∂rademacherSourceLaw σ) = σ^2 := by
  rw [rademacherSourceLaw_integral]
  ring

theorem rademacherSourceLaw_variance (σ : ℝ) : Var[id; rademacherSourceLaw σ] = σ^2 := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq,rademacherSourceLaw_mean,sub_zero]
  exact rademacherSourceLaw_second_moment σ

theorem rademacherSourceLaw_zero : rademacherSourceLaw 0 = Measure.dirac 0 := by
  unfold rademacherSourceLaw
  norm_num [← add_smul,ENNReal.inv_two_add_inv_two]

theorem rademacherSourceLaw_neg_invariant (σ : ℝ) :
    (rademacherSourceLaw σ).map (fun x => -x) = rademacherSourceLaw σ := by
  rw [rademacherSourceLaw,Measure.map_add,Measure.map_smul,Measure.map_smul]
  simp only [Measure.map_dirac,neg_neg]
  · exact add_comm _ _
  all_goals fun_prop

theorem rademacherSourceLaw_real_isometry_invariant (σ : ℝ) (U : ℝ ≃ₗᵢ[ℝ] ℝ) :
    (rademacherSourceLaw σ).map U = rademacherSourceLaw σ := by
  have hn := U.norm_map σ
  have hs : (U σ)^2 = σ^2 := by
    have h := congrArg (fun t : ℝ => t^2) hn
    simp only [Real.norm_eq_abs] at h
    nlinarith [sq_abs (U σ),sq_abs σ]
  have hu : U σ = σ ∨ U σ = -σ := sq_eq_sq_iff_eq_or_eq_neg.mp hs
  rw [rademacherSourceLaw,Measure.map_add,Measure.map_smul,Measure.map_smul]
  · simp only [Measure.map_dirac, map_neg]
    rcases hu with h | h
    · rw [h]
    · rw [h,neg_neg]; exact add_comm _ _
  all_goals fun_prop

theorem rademacherSourceLaw_gaussian_moments (σ : ℝ) :
    (∫ x, x ∂rademacherSourceLaw σ) = (∫ x, x ∂gaussianReal 0 (σ^2).toNNReal) ∧
    (∫ x, x^2 ∂rademacherSourceLaw σ) = (∫ x, x^2 ∂gaussianReal 0 (σ^2).toNNReal) := by
  refine ⟨by simp [rademacherSourceLaw_mean], ?_⟩
  have h := variance_eq_sub
    (show MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 (σ^2).toNNReal) from
      IsGaussian.hasGaussianLaw_id.memLp_two)
  rw [rademacherSourceLaw_second_moment]
  simpa [variance_fun_id_gaussianReal,integral_id_gaussianReal,
    Real.toNNReal_of_nonneg (sq_nonneg σ)] using h

theorem rademacherSourceLaw_not_gaussian (σ : ℝ) (hσ : σ ≠ 0) :
    ¬ IsGaussian (rademacherSourceLaw σ) := by
  intro hg
  letI := hg
  have he := (IsGaussian.hasGaussianLaw_id (μ := rademacherSourceLaw σ)).map_eq_gaussianReal
  simp only [Measure.map_id,id_eq,rademacherSourceLaw_mean,rademacherSourceLaw_variance] at he
  have hv : (σ^2).toNNReal ≠ 0 := by
    exact ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero hσ))
  letI := nullSingletonClass_gaussianReal (μ := 0) hv
  have hatom := congrArg (fun μ : Measure ℝ => μ {σ}) he
  have hneg : -σ ≠ σ := by intro h; apply hσ; linarith
  norm_num [rademacherSourceLaw,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply,Set.mem_singleton_iff,hneg] at hatom

end ProSto.Gaussian
