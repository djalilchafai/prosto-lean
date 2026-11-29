import ProSto.Gaussian.HeatSourceDensity
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The ordinary time derivative of the actual source Gaussian heat density. -/
open MeasureTheory ProbabilityTheory Classical
noncomputable section
namespace ProSto.Gaussian

theorem sourceHeatKernel_hasDerivAt_time (n : ℕ) (t : ℝ) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s : ℝ => sourceHeatKernel n s x)
      ((‖x‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t)) * sourceHeatKernel n t x) t := by
  have hbase : 2 * Real.pi * t ≠ 0 := by positivity
  have hp : HasDerivAt (fun s : ℝ => (2 * Real.pi * s) ^ (-(n : ℝ) / 2))
      (-(n : ℝ) / (2 * t) * (2 * Real.pi * t) ^ (-(n : ℝ) / 2)) t := by
    have hh := ((hasDerivAt_id t).const_mul (2 * Real.pi)).rpow_const
      (p := -(n : ℝ) / 2) (Or.inl hbase)
    convert hh using 1
    · funext s
      rfl
    · dsimp only [id_eq]
      rw [Real.rpow_sub_one hbase]
      field_simp
  have he : HasDerivAt (fun s : ℝ => -‖x‖ ^ 2 / (2 * s))
      (‖x‖ ^ 2 / (2 * t ^ 2)) t := by
    have hh := (hasDerivAt_const t (-‖x‖ ^ 2)).div
      ((hasDerivAt_id t).const_mul 2) (by positivity : 2 * t ≠ 0)
    convert hh using 1
    · funext s
      rfl
    · dsimp only [id_eq]
      field_simp
      ring
  convert hp.mul he.exp using 1
  · rfl
  · unfold sourceHeatKernel
    ring

theorem sourceHeatKernel_deriv_time (n : ℕ) (t : ℝ) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s : ℝ => sourceHeatKernel n s x) t =
      (‖x‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t)) * sourceHeatKernel n t x :=
  (sourceHeatKernel_hasDerivAt_time n t ht x).deriv

end ProSto.Gaussian
