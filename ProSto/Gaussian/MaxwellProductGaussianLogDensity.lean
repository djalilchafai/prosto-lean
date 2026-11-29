import ProSto.Gaussian.MaxwellGaussianSmoothConvolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Coordinate logarithmic potentials for product Gaussian smoothing

Source: `ch-gaussiennes.tex:thm:maxwell`, lines 412–416 and 427–433.
For the actual Gaussian-regularized product input, product integration factors
the joint convolution kernel into one-dimensional smooth positive factors.
Taking logarithms derives the smooth coordinate potentials rather than assuming
a log-separable representation. This is specialized to Gaussian smoothing;
it does not assert a factorization theorem for arbitrary smooth densities.
-/

open MeasureTheory
open scoped ContDiff

namespace ProSto.Gaussian

noncomputable section

/-- A coordinate Gaussian convolution factor, before scalar normalization. -/
def maxwellCoordinateGaussianSmoothing (μ : Measure ℝ) (s t : ℝ) : ℝ :=
  ∫ y, maxwellGaussianKernel (s * (t - y)) ∂μ

theorem maxwellCoordinateGaussianSmoothing_integrable
    (μ : Measure ℝ) [IsFiniteMeasure μ] (s t : ℝ) :
    Integrable (fun y => maxwellGaussianKernel (s * (t - y))) μ := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop [maxwellGaussianKernel])
  filter_upwards [] with y
  unfold maxwellGaussianKernel
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖s * (t-y)‖])

theorem maxwellCoordinateGaussianSmoothing_pos
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (s t : ℝ) :
    0 < maxwellCoordinateGaussianSmoothing μ s t := by
  unfold maxwellCoordinateGaussianSmoothing
  exact integral_exp_pos (maxwellCoordinateGaussianSmoothing_integrable μ s t)

theorem maxwellCoordinateGaussianSmoothing_contDiff
    (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ) :
    ContDiff ℝ ∞ (maxwellCoordinateGaussianSmoothing μ s) := by
  unfold maxwellCoordinateGaussianSmoothing
  simpa only [one_mul, smul_eq_mul, id_eq] using
    maxwellGaussian_scaled_integral_contDiff (μ := μ) id measurable_id s 1

/-- Product integration factors the actual Gaussian convolution kernel over a
product input law. The exponent uses the Euclidean coordinate square sum. -/
theorem maxwell_product_gaussian_smoothing_factorization
    {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (s : ℝ) (x : Fin n → ℝ) :
    (∫ y : Fin n → ℝ,
      Real.exp (-(∑ i, (s * (x i - y i)) ^ 2) / 2) ∂Measure.pi μ) =
      ∏ i, maxwellCoordinateGaussianSmoothing (μ i) s (x i) := by
  have hKernel (y : Fin n → ℝ) :
      Real.exp (-(∑ i, (s * (x i - y i)) ^ 2) / 2) =
        ∏ i, maxwellGaussianKernel (s * (x i - y i)) := by
    simp only [maxwellGaussianKernel, Real.norm_eq_abs, sq_abs]
    rw [← Real.exp_sum]
    congr 1
    simp [← Finset.sum_div, ← Finset.sum_neg_distrib]
  simp_rw [hKernel]
  exact integral_fintype_prod_eq_prod
    (fun i y => maxwellGaussianKernel (s * (x i - y)))

/-- The product Gaussian smoothing kernel has a sum of smooth one-coordinate
log potentials. No coordinate factorization or log-separability is assumed. -/
theorem maxwell_product_gaussian_smoothing_log_potentials
    {n : ℕ} (_hn : 2 ≤ n)
    (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (s : ℝ) :
    ∃ h : Fin n → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (h i)) ∧
      ∀ x : Fin n → ℝ,
        Real.log (∫ y : Fin n → ℝ,
          Real.exp (-(∑ i, (s * (x i - y i)) ^ 2) / 2) ∂Measure.pi μ) =
          ∑ i, h i (x i) := by
  refine ⟨fun i t => Real.log (maxwellCoordinateGaussianSmoothing (μ i) s t), ?_, ?_⟩
  · intro i
    exact (maxwellCoordinateGaussianSmoothing_contDiff (μ i) s).log
      (fun t => ne_of_gt (maxwellCoordinateGaussianSmoothing_pos (μ i) s t))
  · intro x
    rw [maxwell_product_gaussian_smoothing_factorization]
    exact Real.log_prod (fun i _ => ne_of_gt
      (maxwellCoordinateGaussianSmoothing_pos (μ i) s (x i)))

/-- Include the positive one-dimensional Gaussian normalizing constant `c`.
The joint normalizing factor is `c^n`; each coordinate potential gains `log c`.
For smoothing scale `ε > 0`, use `s = ε⁻¹` and `c = (sqrt (2*π*ε²))⁻¹`. -/
theorem maxwell_normalized_product_gaussian_smoothing_log_potentials
    {n : ℕ} (hn : 2 ≤ n)
    (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (s c : ℝ) (hc : 0 < c) :
    ∃ h : Fin n → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (h i)) ∧
      ∀ x : Fin n → ℝ,
        Real.log (c ^ n * ∫ y : Fin n → ℝ,
          Real.exp (-(∑ i, (s * (x i - y i)) ^ 2) / 2) ∂Measure.pi μ) =
          ∑ i, h i (x i) := by
  obtain ⟨h, hh, hlog⟩ := maxwell_product_gaussian_smoothing_log_potentials hn μ s
  refine ⟨fun i t => Real.log c + h i t, ?_, ?_⟩
  · intro i
    exact contDiff_const.add (hh i)
  · intro x
    have hpos : 0 < (∫ y : Fin n → ℝ,
        Real.exp (-(∑ i, (s * (x i - y i)) ^ 2) / 2) ∂Measure.pi μ) := by
      rw [maxwell_product_gaussian_smoothing_factorization]
      exact Finset.prod_pos (fun i _ => maxwellCoordinateGaussianSmoothing_pos (μ i) s (x i))
    rw [Real.log_mul (ne_of_gt (pow_pos hc n)) (ne_of_gt hpos), Real.log_pow, hlog]
    simp [Finset.sum_add_distrib]

end
end ProSto.Gaussian
