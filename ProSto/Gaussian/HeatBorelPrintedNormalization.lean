import ProSto.Gaussian.HeatBorelPrintedSourceTheorem
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Exact normalization/nonvacuity of the literal convolution, including
nonintegrable bounded input1 and dimension0. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Gaussian

theorem heatBorelPrintedKernel_gaussian_product (n : ℕ) (t : ℝ≥0) (x : Fin n → ℝ) :
    (∏ i, gaussianPDFReal 0 t (x i)) = heatBorelPrintedKernel n t x := by
  simp only [gaussianPDFReal_def,sub_zero,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← Real.exp_sum,heatBorelPrintedKernel]
  rw [← Finset.sum_div,← Finset.sum_neg_distrib]
  simp only [inv_pow,div_eq_mul_inv,mul_comm]

theorem heatBorelPrintedKernel_integral_one (n : ℕ) (t : ℝ) (ht : 0<t) :
    (∫ x : Fin n → ℝ, heatBorelPrintedKernel n t x) = 1 := by
  let v : ℝ≥0 := ⟨t,ht.le⟩
  have hv : v≠0 := by exact ne_of_gt (show 0<v from ht)
  have he : heatBorelPrintedKernel n t = (fun x : Fin n → ℝ => ∏ i, gaussianPDFReal 0 v (x i)) :=
    funext (fun x => (heatBorelPrintedKernel_gaussian_product n v x).symm)
  rw [he,integral_fintype_prod_volume_eq_prod]
  simp only [integral_gaussianPDFReal_eq_one 0 hv,Finset.prod_const_one]

theorem heatBorelPrintedConvolution_one (n : ℕ) (t : ℝ) (ht : 0<t) (x : Fin n → ℝ) :
    heatBorelPrintedConvolution n (fun _ => 1) t x = 1 := by
  unfold heatBorelPrintedConvolution
  simp only [one_mul]
  rw [integral_sub_left_eq_self (heatBorelPrintedKernel n t) volume x]
  exact heatBorelPrintedKernel_integral_one n t ht
end ProSto.Gaussian
