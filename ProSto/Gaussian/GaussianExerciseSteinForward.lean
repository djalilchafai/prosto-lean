import ProSto.Gaussian.GaussianExerciseSteinTestDomain
import ProSto.Brownian.GaussianAffineTailIntegral

/-! Gaussian integration by parts on the explicitly named two-polynomial
C¹ test domain. Every required integral is derived from that domain. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Gaussian

theorem gaussianExerciseStein_weight_integrable {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1:ℝ≥0) ≠ 0)] at hf
  have hh := (integrable_withDensity_iff_integrable_smul₀'
    (measurable_gaussianPDF 0 1).aemeasurable
    (Filter.Eventually.of_forall (fun x => gaussianPDF_lt_top (μ := 0) (v := 1) (x := x)))).mp hf
  simpa only [toReal_gaussianPDF,smul_eq_mul] using hh

theorem gaussianExerciseStein_forward_canonical {f : ℝ → ℝ}
    (hf : GaussianExerciseSteinTest f) :
    Integrable f (gaussianReal 0 1) ∧ Integrable (deriv f) (gaussianReal 0 1) ∧
    Integrable (fun x => x*f x) (gaussianReal 0 1) ∧
    (∫ x, deriv f x ∂gaussianReal 0 1) = (∫ x, x*f x ∂gaussianReal 0 1) := by
  have hfi := gaussianExerciseStein_growth_integrable hf.smooth.continuous.aestronglyMeasurable hf.growth
  have hfdi := gaussianExerciseStein_growth_integrable hf.smooth.continuous_deriv_one.aestronglyMeasurable hf.derivative_growth
  have hxfi := gaussianExerciseStein_growth_integrable
    (continuous_id.mul hf.smooth.continuous).aestronglyMeasurable
    (gaussianExerciseStein_growth_mul_id hf.growth)
  refine ⟨hfi,hfdi,hxfi,?_⟩
  have hwf := gaussianExerciseStein_weight_integrable hfi
  have hwfd := gaussianExerciseStein_weight_integrable hfdi
  have hwxf := gaussianExerciseStein_weight_integrable hxfi
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := gaussianPDFReal 0 1) (u' := fun x => -x*gaussianPDFReal 0 1 x)
    (v := f) (v' := deriv f)
    (fun x hx => by simpa using ProSto.Brownian.gaussianPDFReal_zero_hasDerivAt 1 (by norm_num) x)
    (fun x hx => (hf.smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    hwfd
    (by convert hwxf.neg using 1 <;> ext x <;> simp only [Pi.mul_apply,Pi.neg_apply,id_eq] <;> ring)
    hwf
  calc
    (∫ x, deriv f x ∂gaussianReal 0 1) = ∫ x, gaussianPDFReal 0 1 x * deriv f x := by
      rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
      rfl
    _ = -(∫ x, (-x*gaussianPDFReal 0 1 x)*f x) := hh
    _ = ∫ x, gaussianPDFReal 0 1 x*(x*f x) := by
      rw [← integral_neg]
      congr 1
      funext x
      ring
    _ = ∫ x, x*f x ∂gaussianReal 0 1 := by
      rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
      rfl

end ProSto.Gaussian
