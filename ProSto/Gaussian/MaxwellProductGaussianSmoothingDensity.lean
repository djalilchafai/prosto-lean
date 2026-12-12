import ProSto.Gaussian.MaxwellProductGaussianLogDensity
import ProSto.Gaussian.MaxwellSmoothingConvolutionKernel
import ProSto.Gaussian.MaxwellIsotropicGaussianDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The product Gaussian smoothing kernel is the density of the smoothed law

Source: `ch-gaussiennes.tex:thm:maxwell`, lines 427–433 and 412–416. This
identifies the concrete factorized kernel with convolution by the actual
standard Gaussian product law, so the derived coordinate log potentials apply
to a density of the regularized product law.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped ContDiff

namespace ProSto.Gaussian

noncomputable section

/-- The standard one-dimensional Gaussian normalizing constant. -/
def maxwellStandardGaussianNormalizer : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

theorem maxwellStandardGaussianNormalizer_pos :
    0 < maxwellStandardGaussianNormalizer := by
  unfold maxwellStandardGaussianNormalizer
  positivity

theorem maxwell_standard_gaussianPDF_kernel (x : ℝ) :
    gaussianPDF 0 1 x = ENNReal.ofReal
      (maxwellStandardGaussianNormalizer * maxwellGaussianKernel x) := by
  rw [gaussianPDF]
  refine congrArg ENNReal.ofReal ?_
  simp [gaussianPDFReal_def, maxwellStandardGaussianNormalizer,
    maxwellGaussianKernel, Real.norm_eq_abs, sq_abs]

/-- Product input smoothed with actual independent standard Gaussian noise has
exactly the normalized convolution density used by the log-potential theorem. -/
theorem maxwell_product_standard_gaussian_smoothing_has_density
    (n : ℕ) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).conv (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) =
      volume.withDensity (fun x : Fin n → ℝ => ENNReal.ofReal
        (maxwellStandardGaussianNormalizer ^ n *
          ∫ y : Fin n → ℝ,
            Real.exp (-(∑ i, (x i - y i) ^ 2) / 2) ∂Measure.pi μ)) := by
  classical
  rw [gaussianReal_product_has_density n 1 (by norm_num)]
  rw [finiteMeasure_conv_withDensity_eq_kernel (Measure.pi μ)
    (fun x : Fin n → ℝ => ∏ i, gaussianPDF 0 1 (x i)) (by fun_prop)]
  congr 1
  funext x
  simp_rw [maxwell_standard_gaussianPDF_kernel]
  have hFactor (y : Fin n → ℝ) :
      (∏ i, maxwellStandardGaussianNormalizer * maxwellGaussianKernel (x i - y i)) =
        maxwellStandardGaussianNormalizer ^ n *
          Real.exp (-(∑ i, (x i - y i) ^ 2) / 2) := by
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      maxwellGaussianKernel, Real.norm_eq_abs, sq_abs]
    rw [← Real.exp_sum]
    congr 2
    simp [← Finset.sum_div, ← Finset.sum_neg_distrib]
  have hInt : Integrable (fun y : Fin n → ℝ =>
      ∏ i, maxwellStandardGaussianNormalizer * maxwellGaussianKernel (x i - y i))
      (Measure.pi μ) := by
    apply Integrable.fintype_prod (f := fun i y =>
      maxwellStandardGaussianNormalizer * maxwellGaussianKernel (x i - y))
    intro i
    have hi : Integrable (fun y : ℝ => maxwellGaussianKernel (x i - y)) (μ i) := by
      simpa using maxwellCoordinateGaussianSmoothing_integrable (μ i) 1 (x i)
    exact hi.const_mul maxwellStandardGaussianNormalizer
  have hNN : ∀ y : Fin n → ℝ,
      0 ≤ ∏ i, maxwellStandardGaussianNormalizer * maxwellGaussianKernel (x i - y i) := by
    intro y
    exact Finset.prod_nonneg (fun i _ =>
      mul_nonneg (le_of_lt maxwellStandardGaussianNormalizer_pos) (Real.exp_pos _).le)
  simp only [Pi.sub_apply]
  have hProd (y : Fin n → ℝ) :
      ENNReal.ofReal (∏ i, maxwellStandardGaussianNormalizer * maxwellGaussianKernel (x i - y i)) =
        ∏ i, ENNReal.ofReal (maxwellStandardGaussianNormalizer * maxwellGaussianKernel (x i - y i)) :=
    ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      mul_nonneg (le_of_lt maxwellStandardGaussianNormalizer_pos) (Real.exp_pos _).le)
  simp_rw [← hProd]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall hNN)]
  congr 1
  simp_rw [hFactor]
  exact integral_const_mul _ _

/-- Every continuous nonnegative density of the actual regularized product law
has a sum of smooth coordinate log potentials. This transports the derived
kernel identity through uniqueness of density; no log-separability is assumed. -/
theorem maxwell_product_standard_gaussian_density_log_potentials
    {n : ℕ} (hn : 2 ≤ n) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)]
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hDensity :
      (Measure.pi μ).conv (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) =
        volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    ∃ h : Fin n → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (h i)) ∧
      ∀ x : Fin n → ℝ, Real.log (f x) = ∑ i, h i (x i) := by
  let k : (Fin n → ℝ) → ℝ := fun x =>
    maxwellStandardGaussianNormalizer ^ n * ∫ y : Fin n → ℝ,
      Real.exp (-(∑ i, (x i - y i) ^ 2) / 2) ∂Measure.pi μ
  have hK (x : Fin n → ℝ) : k x = maxwellStandardGaussianNormalizer ^ n *
      ∏ i, maxwellCoordinateGaussianSmoothing (μ i) 1 (x i) := by
    dsimp [k]
    congr 1
    simpa only [one_mul] using maxwell_product_gaussian_smoothing_factorization μ 1 x
  have hkcont : Continuous k := by
    have hc : Continuous (fun x : Fin n → ℝ => maxwellStandardGaussianNormalizer ^ n *
        ∏ i, maxwellCoordinateGaussianSmoothing (μ i) 1 (x i)) := by
      have hci : ∀ i, Continuous (maxwellCoordinateGaussianSmoothing (μ i) 1) := fun i =>
        (maxwellCoordinateGaussianSmoothing_contDiff (μ i) 1).continuous
      fun_prop
    exact hc.congr (fun x => (hK x).symm)
  have hkpos : ∀ x, 0 < k x := by
    intro x
    rw [hK]
    exact mul_pos (pow_pos maxwellStandardGaussianNormalizer_pos n)
      (Finset.prod_pos (fun i _ => maxwellCoordinateGaussianSmoothing_pos (μ i) 1 (x i)))
  have hMeasures : volume.withDensity (fun x => ENNReal.ofReal (f x)) =
      volume.withDensity (fun x => ENNReal.ofReal (k x)) :=
    hDensity.symm.trans (maxwell_product_standard_gaussian_smoothing_has_density n μ)
  have hAE := (withDensity_eq_iff_of_sigmaFinite
    (ENNReal.continuous_ofReal.comp hf).measurable.aemeasurable
    (ENNReal.continuous_ofReal.comp hkcont).measurable.aemeasurable).mp hMeasures
  have hPoint := (Continuous.ae_eq_iff_eq volume
    (ENNReal.continuous_ofReal.comp hf) (ENNReal.continuous_ofReal.comp hkcont)).mp hAE
  have hfEq : f = k := by
    funext x
    exact (ENNReal.ofReal_eq_ofReal_iff (hf_nonneg x) (le_of_lt (hkpos x))).mp
      (congrFun hPoint x)
  obtain ⟨h, hh, hlog⟩ := maxwell_normalized_product_gaussian_smoothing_log_potentials
    hn μ 1 maxwellStandardGaussianNormalizer maxwellStandardGaussianNormalizer_pos
  refine ⟨h, hh, ?_⟩
  intro x
  rw [hfEq]
  simpa only [one_mul] using hlog x

end
end ProSto.Gaussian
