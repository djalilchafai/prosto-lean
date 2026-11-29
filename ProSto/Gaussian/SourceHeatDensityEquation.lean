import ProSto.Gaussian.HeatSourceEquation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.TaylorIntegral

/-! The explicit density of N(0,tI) and its heat equation, in
`ch-gaussiennes.tex` lines 462–471. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Laplacian
noncomputable section

namespace ProSto.Gaussian

/-- The printed positive-time density on Euclidean space. -/
theorem canonical_heat_kernel_density (n : ℕ) (t : ℝ≥0) (ht : 0 < t) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      volume.withDensity (fun x => ENNReal.ofReal
        ((2 * Real.pi * (t : ℝ)) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * (t : ℝ))))) := by
  rw [← sourceHeatLaw_eq_multivariateGaussian]
  exact sourceHeatLaw_density n t ht

/-- The sum of the second partial derivatives appearing in the source is
the Euclidean Laplacian of the actual heat density. -/
theorem canonical_heat_kernel_laplacian (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (Δ (sourceHeatKernel n t)) x = ∑ i : Fin n, deriv (deriv (fun r : ℝ =>
      sourceHeatKernel n t (x + r • (EuclideanSpace.basisFun (Fin n) ℝ) i))) 0 := by
  let f := sourceHeatKernel n t
  have hf : ContDiff ℝ 2 f := by
    unfold f sourceHeatKernel
    exact contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const _).exp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  let v := (EuclideanSpace.basisFun (Fin n) ℝ) i
  have hline : deriv (fun r : ℝ => f (x + r • v)) =
      fun r => iteratedFDeriv ℝ 1 f (x + r • v) (fun _ => v) := by
    funext r
    rw [(hf.differentiable (by norm_num) _).deriv_comp_add_smul]
    simp [iteratedFDeriv_one_apply]
  change iteratedFDeriv ℝ 2 f x ![v,v] = deriv (deriv (fun r : ℝ => f (x + r • v))) 0
  rw [hline]
  have h := (show ContDiffAt ℝ (1 + 1 : ℕ) f (x + (0 : ℝ) • v) from hf.contDiffAt).deriv_fderiv_add_smul
    (n := 1) (x := x) (y := v) (t := (0 : ℝ))
  have hv : (![v,v] : Fin 2 → _) = fun _ => v := by funext j; fin_cases j <;> rfl
  simpa [hv] using h.symm

/-- At every positive time the ordinary derivative of the density in time
exists, and equals half its spatial Laplacian. -/
theorem canonical_heat_kernel_heat_equation (n : ℕ) (t : ℝ) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s : ℝ => sourceHeatKernel n s x)
      ((1 / 2 : ℝ) * (Δ (sourceHeatKernel n t)) x) t := by
  rw [canonical_heat_kernel_laplacian]
  change HasDerivAt _ ((1 / 2 : ℝ) * sourceHeatLaplacian n t x) t
  rw [← sourceHeatKernel_heatEquation n t ht x, sourceHeatKernel_deriv_time n t ht x]
  exact sourceHeatKernel_hasDerivAt_time n t ht x

end ProSto.Gaussian
