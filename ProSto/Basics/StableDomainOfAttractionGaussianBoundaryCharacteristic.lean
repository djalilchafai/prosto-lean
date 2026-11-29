import ProSto.Basics.StableDomainOfAttractionGaussianBoundaryTailMoment
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import ProSto.Martingales.MartingaleCltCharacteristicRemainder

/-! The actual characteristic function of the centered boundary law and
an exponential-derived cosine Taylor bound. These are analytic steps for
the infinite-variance Gaussian counterexample, not an assumed CLT. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_cos_quadratic_remainder (z : ℝ) :
    |Real.cos z-(1-z^2/2)| ≤ |z|^3*Real.exp |z| := by
  have h := ProSto.Martingales.martingaleClt_characteristic_taylor 1 z
  have hr : (ProSto.Martingales.martingaleCltCharacteristicRemainder 1 z).re =
      Real.cos z-(1-z^2/2) := by
    unfold ProSto.Martingales.martingaleCltCharacteristicRemainder
    simp only [one_mul,one_pow,Complex.sub_re,Complex.add_re,Complex.one_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,sub_zero,add_zero]
    rw [Complex.exp_ofReal_mul_I_re]
    ring
  rw [← hr]
  exact (Complex.abs_re_le_norm _).trans (by simpa only [abs_one,one_mul] using h)

theorem stableDomainGaussianBoundaryLaw_characteristic_cos (u : ℝ) :
    charFun stableDomainGaussianBoundaryLaw u =
      (↑(∫ x : ℝ, Real.cos (x*u) ∂paretoMeasure 1 2) : ℂ) := by
  let μ := paretoMeasure 1 (2 : ℝ)
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)
  let f : ℝ → ℂ := fun x => Complex.exp ((↑(x*u) : ℂ)*Complex.I)
  let g : ℝ → ℂ := fun x => Complex.exp ((↑((-x)*u) : ℂ)*Complex.I)
  have hi (ν : Measure ℝ) [IsProbabilityMeasure ν] : Integrable f ν := by
    apply (integrable_const (1 : ℝ)).mono (by fun_prop)
    filter_upwards [] with x
    simp only [f,Complex.norm_exp_ofReal_mul_I,Real.norm_eq_abs,abs_one]
    exact le_rfl
  have hf : Integrable f μ := hi μ
  have hg : Integrable g μ := by
    apply (integrable_const (1 : ℝ)).mono (by fun_prop)
    filter_upwards [] with x
    simp only [g,Complex.norm_exp_ofReal_mul_I,Real.norm_eq_abs,abs_one]
    exact le_rfl
  have hn : Integrable f (μ.map (fun x : ℝ => -x)) := hi _
  have hfr (x : ℝ) : (f x).re = Real.cos (x*u) := Complex.exp_ofReal_mul_I_re _
  have hfi (x : ℝ) : (f x).im = Real.sin (x*u) := Complex.exp_ofReal_mul_I_im _
  have hgr (x : ℝ) : (g x).re = Real.cos (x*u) := by
    change (Complex.exp ((↑((-x)*u) : ℂ)*Complex.I)).re = _
    rw [Complex.exp_ofReal_mul_I_re,neg_mul,Real.cos_neg]
  have hgi (x : ℝ) : (g x).im = -Real.sin (x*u) := by
    change (Complex.exp ((↑((-x)*u) : ℂ)*Complex.I)).im = _
    rw [Complex.exp_ofReal_mul_I_im,neg_mul,Real.sin_neg]
  have hp (x : ℝ) : (1/2 : ℂ)*f x+(1/2 : ℂ)*g x = (Real.cos (x*u) : ℂ) := by
    have hh : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
    rw [hh]
    apply Complex.ext
    · simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        hfr,hfi,hgr,hgi,zero_mul,mul_zero,sub_zero]
      ring
    · simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        hfr,hfi,hgr,hgi,zero_mul,mul_zero,add_zero]
      ring
  rw [charFun_apply]
  have he : (fun x : ℝ => Complex.exp ((↑(inner ℝ x u) : ℂ)*Complex.I)) = f := by
    funext x
    dsimp [f]
    congr 1
    try simp only [Real.inner_apply,starRingEnd_apply,star_trivial]
    push_cast
    ring
  rw [he]
  change (∫ x : ℝ, f x ∂((1/2 : ℝ≥0) • μ+(1/2 : ℝ≥0) • μ.map (fun x : ℝ => -x))) = _
  rw [integral_add_measure hf.smul_measure_nnreal hn.smul_measure_nnreal,
    integral_smul_nnreal_measure,integral_smul_nnreal_measure,
    integral_map (by fun_prop) (by fun_prop)]
  change (1/2 : ℝ≥0) • (∫ x, f x ∂μ)+(1/2 : ℝ≥0) • (∫ x, g x ∂μ) = _
  have hsmul (z : ℂ) : (1/2 : ℝ≥0) • z = (1/2 : ℂ)*z := by
    rw [NNReal.smul_def,Complex.real_smul]
    congr 1
    norm_num
  rw [hsmul,hsmul]
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (hf.const_mul (1/2 : ℂ)) (hg.const_mul (1/2 : ℂ))]
  simp_rw [hp]
  exact integral_complex_ofReal

end ProSto.Basics
