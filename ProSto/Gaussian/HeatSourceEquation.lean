import ProSto.Gaussian.HeatSourceDirectionalDerivatives
import ProSto.Gaussian.HeatSourceTimeDerivative

/-!
# The source heat equation for the actual Gaussian density

The Laplacian is the sum of actual second derivatives in the standard
orthonormal coordinate directions, evaluated at the spatial point x.
-/
open MeasureTheory ProbabilityTheory Classical
noncomputable section
namespace ProSto.Gaussian

def sourceHeatLaplacian (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, deriv (deriv (fun r : ℝ => sourceHeatKernel n t
    (x + r • (EuclideanSpace.basisFun (Fin n) ℝ) i))) 0

theorem sourceHeatLaplacian_formula (n : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sourceHeatLaplacian n t x =
      (‖x‖ ^ 2 / t ^ 2 - (n : ℝ) / t) * sourceHeatKernel n t x := by
  have hn : (∑ i : Fin n, x i ^ 2) = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  unfold sourceHeatLaplacian
  simp_rw [sourceHeatKernel_second_direction]
  have hi (i : Fin n) : inner ℝ x ((EuclideanSpace.basisFun (Fin n) ℝ) i) = x i := by
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  have hb (i : Fin n) : ‖(EuclideanSpace.basisFun (Fin n) ℝ) i‖ ^ 2 = 1 := by
    simp
  simp only [hi, hb, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn]
  ring

/-- The literal time derivative equals half the spatial Laplacian for every
positive time, including the degenerate zero-dimensional identity. -/
theorem sourceHeatKernel_heatEquation (n : ℕ) (t : ℝ) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s : ℝ => sourceHeatKernel n s x) t = (1 / 2 : ℝ) * sourceHeatLaplacian n t x := by
  rw [sourceHeatKernel_deriv_time n t ht x, sourceHeatLaplacian_formula]
  ring

end ProSto.Gaussian
