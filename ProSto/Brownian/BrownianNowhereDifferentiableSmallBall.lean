import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Gaussian small-ball bounds for the simultaneous nowhere-differentiability
argument (English1764–1770; French archive1793–1795). Positive variance is
explicit: a zero-variance Gaussian would invalidate the density bound. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

lemma brownianNowhere_gaussian_density_bound (v : ℝ≥0) (hv : 0<v) (x : ℝ) :
    gaussianPDFReal 0 v x≤(Real.sqrt (v : ℝ))⁻¹ := by
  have hvR : (0 : ℝ)<v := hv
  have hs : Real.sqrt (v : ℝ)≤Real.sqrt (2*Real.pi*v) := by
    apply Real.sqrt_le_sqrt
    nlinarith [Real.two_le_pi]
  have he : Real.exp (-(x-0)^2/(2*(v : ℝ)))≤1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  unfold gaussianPDFReal
  calc
    _ ≤ (Real.sqrt (2*Real.pi*v))⁻¹*1 := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ (Real.sqrt (v : ℝ))⁻¹ := by
      rw [mul_one]
      simpa only [one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.mpr hvR) hs

lemma brownianNowhere_gaussian_small_ball (v : ℝ≥0) (hv : 0<v) (r : ℝ) (hr : 0≤r) :
    (gaussianReal 0 v).real {x : ℝ | |x|≤r}≤2*r/Real.sqrt (v : ℝ) := by
  have hset : {x : ℝ | |x|≤r}=Icc (-r) r := by ext x; simp only [Set.mem_ofPred_eq,Set.mem_Icc,abs_le]
  rw [hset]
  have he : (gaussianReal 0 v).real (Icc (-r) r)=
      ∫ x in Icc (-r) r, gaussianPDFReal 0 v x := by
    rw [measureReal_def,gaussianReal_apply_eq_integral 0 hv.ne',ENNReal.toReal_ofReal]
    exact integral_nonneg (fun x => gaussianPDFReal_nonneg _ _ x)
  rw [he]
  calc
    _ ≤ ∫ _ in Icc (-r) r, (Real.sqrt (v : ℝ))⁻¹ :=
      integral_mono_ae (integrable_gaussianPDFReal _ _).restrict (integrable_const _)
        (Filter.Eventually.of_forall (brownianNowhere_gaussian_density_bound v hv))
    _ = _ := by
      simp only [integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,smul_eq_mul]
      rw [ENNReal.toReal_ofReal (by linarith : 0≤r-(-r))]
      ring

lemma brownianNowhere_gaussian_mesh_small_ball (v : ℝ≥0) (hv : 0<v) (C : ℝ) (hC : 0≤C) :
    (gaussianReal 0 v).real {x : ℝ | |x|≤C*v}≤2*C*Real.sqrt (v : ℝ) := by
  have h := brownianNowhere_gaussian_small_ball v hv (C*v) (by positivity)
  apply h.trans_eq
  have hs := Real.sq_sqrt (show (0 : ℝ)≤v from v.property)
  have hp : Real.sqrt (v : ℝ)≠0 := (Real.sqrt_pos.mpr (show (0 : ℝ)<v from hv)).ne'
  field_simp
  nlinarith

end ProSto.Brownian
