import ProSto.Gaussian.HeatSourceScaling
import ProSto.Gaussian.GaussianDensityCanonical

/-! Source heat density, derived for the actual N(0,tI) family rather than
assumed as an interface for the long-time calculation. -/
open MeasureTheory ProbabilityTheory Matrix Classical
open scoped ENNReal NNReal MatrixOrder
noncomputable section
namespace ProSto.Gaussian

def sourceHeatKernel (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * t))

theorem sourceHeatLaw_density (n : ℕ) (t : ℝ≥0) (ht : 0 < t) :
    sourceHeatLaw n t = volume.withDensity (fun x => ENNReal.ofReal (sourceHeatKernel n t x)) := by
  have htR : (0 : ℝ) < t := ht
  let K : Matrix (Fin n) (Fin n) ℝ := (t : ℝ) • 1
  have hp : K.PosSemidef := Matrix.PosSemidef.one.smul (le_of_lt htR)
  have hd : K.det = (t : ℝ) ^ n := by simp [K]
  have hu : IsUnit K := (Matrix.isUnit_iff_isUnit_det K).mpr (isUnit_iff_ne_zero.mpr (by
    rw [hd]
    exact pow_ne_zero n htR.ne'))
  have hi : K⁻¹ = (t : ℝ)⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    simp only [K, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    rw [mul_inv_cancel₀ htR.ne', one_smul]
  have he (x : EuclideanSpace ℝ (Fin n)) :
      Matrix.toEuclideanCLM (𝕜 := ℝ) K⁻¹ x = (t : ℝ)⁻¹ • x := by
    rw [hi]
    ext i
    simp
  rw [sourceHeatLaw_eq_multivariateGaussian,
    multivariateGaussian_invertible_density 0 K hp hu]
  congr 1
  funext x
  congr 1
  simp only [sub_zero, he, real_inner_smul_left, real_inner_self_eq_norm_sq, hd,
    sourceHeatKernel]
  have hpow : ((t : ℝ) ^ n) ^ (-(1 : ℝ) / 2) = (t : ℝ) ^ (-(n : ℝ) / 2) := by
    calc
      _ = (t : ℝ) ^ ((n : ℝ) * (-(1 : ℝ) / 2)) := by
        simpa only [Real.rpow_natCast] using (Real.rpow_mul (le_of_lt htR) (n : ℝ) (-(1 : ℝ) / 2)).symm
      _ = _ := by congr 1; ring
  rw [hpow]
  rw [Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) (le_of_lt htR)]

  congr 1
  congr 1
  field_simp

end ProSto.Gaussian
