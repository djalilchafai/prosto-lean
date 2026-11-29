import ProSto.Brownian.WienerSourceProductDensity

/-! The source heat kernel in literal finite real coordinates, with its
actual centered vector Gaussian density. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def sourceWienerHeatKernel (d : ℕ) (t : ℝ≥0) (x : Fin d → ℝ) : ℝ :=
  Real.exp (-(∑ i, (x i)^2)/(2*t))/(Real.sqrt (2*Real.pi*t))^d

theorem sourceWiener_heat_kernel_gaussian_product (d : ℕ) (t : ℝ≥0) (x : Fin d → ℝ) :
    (∏ i, gaussianPDF 0 t (x i))=ENNReal.ofReal (sourceWienerHeatKernel d t x) := by
  have he : (∏ i, gaussianPDFReal 0 t (x i))=sourceWienerHeatKernel d t x := by
    simp only [gaussianPDFReal_def,sub_zero,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,← Real.exp_sum,sourceWienerHeatKernel]
    rw [← Finset.sum_div,← Finset.sum_neg_distrib]
    simp only [inv_pow,div_eq_mul_inv,mul_comm]
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _),he]

theorem sourceWienerHeatKernel_nonnegative (d : ℕ) (t : ℝ≥0) (x : Fin d → ℝ) :
    0 ≤ sourceWienerHeatKernel d t x := div_nonneg (Real.exp_pos _).le (pow_nonneg (Real.sqrt_nonneg _) _)

theorem sourceWiener_heat_kernel_measurable (d : ℕ) (t : ℝ≥0) :
    Measurable (fun x => ENNReal.ofReal (sourceWienerHeatKernel d t x)) := by
  have h : (fun x => ENNReal.ofReal (sourceWienerHeatKernel d t x))=
      fun x => ∏ i, gaussianPDF 0 t (x i) := by funext x; exact (sourceWiener_heat_kernel_gaussian_product d t x).symm
  rw [h]
  exact Finset.measurable_prod _ (fun i _ => (measurable_gaussianPDF 0 t).comp (measurable_pi_apply i))

theorem sourceWiener_gaussian_heat_density (d : ℕ) (t : ℝ≥0) (ht : 0<t) :
    sourceBrownianGaussian d t = volume.withDensity (fun x => ENNReal.ofReal (sourceWienerHeatKernel d t x)) := by
  rw [sourceBrownianGaussian,ProSto.Gaussian.gaussianReal_product_has_density d t (ne_of_gt ht)]
  congr 1
  funext x
  exact sourceWiener_heat_kernel_gaussian_product d t x

end ProSto.Brownian
