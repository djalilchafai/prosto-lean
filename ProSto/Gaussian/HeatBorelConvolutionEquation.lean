import ProSto.Gaussian.HeatBorelClassicalSpatialDerivatives
import ProSto.Gaussian.HeatBorelTimeDifferentiation

/-! The heat equation for the actual convolution with every bounded Borel
real input, with actual ordinary time and coordinate second derivatives. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Gaussian

theorem heatBorelTimeDerivative_half_sum (n : ℕ) (t : ℝ) (ht : 0<t) (z : HeatBorelSpace n) :
    heatBorelTimeDerivative t z = (1/2:ℝ) *
      ∑ i : Fin n, heatBorelSpatialSecond t z ((EuclideanSpace.basisFun (Fin n) ℝ) i) := by
  have hs : (∑ i : Fin n, heatBorelSpatialSecond t z ((EuclideanSpace.basisFun (Fin n) ℝ) i)) =
      sourceHeatLaplacian n t z := by
    unfold sourceHeatLaplacian
    simp_rw [sourceHeatKernel_second_direction]
    rfl
  rw [hs,sourceHeatLaplacian_formula]
  unfold heatBorelTimeDerivative
  ring

theorem heatBorelConvolution_time_coefficient_eq_laplacian {n : ℕ}
    (f : HeatBorelSpace n → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ y, |f y|≤M)
    (t : ℝ) (ht : 0<t) (x : HeatBorelSpace n) :
    (∫ y, f y*heatBorelTimeDerivative t (x-y)) = (1/2:ℝ)*heatBorelConvolutionLaplacian n f t x := by
  have hv (i : Fin n) : ‖(EuclideanSpace.basisFun (Fin n) ℝ) i‖ ≤ 1 := by simp
  have hi (i : Fin n) : Integrable (fun y => f y*heatBorelSpatialSecond t (x-y)
      ((EuclideanSpace.basisFun (Fin n) ℝ) i)) :=
    heatBorelSpatialSecond_integrable f hf M hb t ht x _ (hv i)
  unfold heatBorelConvolutionLaplacian
  simp_rw [heatBorelConvolution_second_deriv f hf M hb t ht x _ (hv _)]
  rw [← integral_finset_sum Finset.univ (fun i _ => hi i),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [heatBorelTimeDerivative_half_sum n t ht (x-y)]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem heatBorelConvolution_heatEquation {n : ℕ}
    (f : HeatBorelSpace n → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ y, |f y|≤M)
    (t : ℝ) (ht : 0<t) (x : HeatBorelSpace n) :
    HasDerivAt (fun s : ℝ => heatBorelConvolution n f s x)
      ((1/2:ℝ)*heatBorelConvolutionLaplacian n f t x) t := by
  have h := (heatBorelConvolution_hasDerivAt_time f hf M hb t ht x).2
  rwa [heatBorelConvolution_time_coefficient_eq_laplacian f hf M hb t ht x] at h

end ProSto.Gaussian
