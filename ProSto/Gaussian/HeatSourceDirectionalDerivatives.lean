import ProSto.Gaussian.HeatSourceDensity
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The source's spatial heat-kernel calculation along actual straight lines.
Both derivatives are ordinary real derivatives; no derivative identity is
assumed as an interface. -/
open MeasureTheory ProbabilityTheory Classical
noncomputable section
namespace ProSto.Gaussian

private def heatQuadraticCurve (C S a b t r : ℝ) : ℝ :=
  C * Real.exp (-(S + 2 * a * r + b * r ^ 2) / (2 * t))

private theorem heatQuadraticCurve_hasDerivAt (C S a b t r : ℝ) :
    HasDerivAt (heatQuadraticCurve C S a b t)
      (-(a + b * r) / t * heatQuadraticCurve C S a b t r) r := by
  have hp : HasDerivAt (fun z : ℝ => -(S + 2 * a * z + b * z ^ 2) / (2 * t))
      (-(a + b * r) / t) r := by
    convert (((((hasDerivAt_id r).const_mul (2 * a)).const_add S).add
      (((hasDerivAt_id r).pow 2).const_mul b)).neg.div_const (2 * t)) using 1
    · funext z
      rfl
    · dsimp
      ring
  unfold heatQuadraticCurve
  convert hp.exp.const_mul C using 1
  ring

private theorem heatQuadraticCurve_deriv (C S a b t r : ℝ) :
    deriv (heatQuadraticCurve C S a b t) r =
      -(a + b * r) / t * heatQuadraticCurve C S a b t r :=
  (heatQuadraticCurve_hasDerivAt C S a b t r).deriv

private theorem heatQuadraticCurve_second (C S a b t : ℝ) :
    deriv (deriv (heatQuadraticCurve C S a b t)) 0 =
      (a ^ 2 / t ^ 2 - b / t) * heatQuadraticCurve C S a b t 0 := by
  have hf : deriv (heatQuadraticCurve C S a b t) =
      fun r => -(a + b * r) / t * heatQuadraticCurve C S a b t r :=
    funext (heatQuadraticCurve_deriv C S a b t)
  rw [hf]
  have hc : HasDerivAt (fun r : ℝ => -(a + b * r) / t) (-b / t) 0 := by
    convert ((((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a).neg.div_const t) using 1
    · funext z
      rfl
    · try dsimp
      ring
  have hh := (hc.mul (heatQuadraticCurve_hasDerivAt C S a b t 0)).deriv
  convert hh using 1
  simp only [mul_zero, add_zero]
  ring

/-- The squared norm along an actual affine line is its quadratic expansion. -/
theorem sourceHeat_norm_sq_line {n : ℕ} (x v : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ‖x + r • v‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x v * r + ‖v‖ ^ 2 * r ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v x, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The source Hessian diagonal evaluated on any actual direction v. -/
theorem sourceHeatKernel_second_direction {n : ℕ} (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    deriv (deriv (fun r : ℝ => sourceHeatKernel n t (x + r • v))) 0 =
      ((inner ℝ x v) ^ 2 / t ^ 2 - ‖v‖ ^ 2 / t) * sourceHeatKernel n t x := by
  have he : (fun r : ℝ => sourceHeatKernel n t (x + r • v)) =
      heatQuadraticCurve ((2 * Real.pi * t) ^ (-(n : ℝ) / 2))
        (‖x‖ ^ 2) (inner ℝ x v) (‖v‖ ^ 2) t := by
    funext r
    simp only [sourceHeatKernel, sourceHeat_norm_sq_line, heatQuadraticCurve]
  rw [he, heatQuadraticCurve_second]
  simp [heatQuadraticCurve, sourceHeatKernel]

end ProSto.Gaussian
