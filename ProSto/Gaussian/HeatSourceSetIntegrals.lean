import ProSto.Gaussian.HeatSourceLongTimeProfile
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Actual heat-law probabilities and set integrals in the source long-time
calculation, derived from the Gaussian density. -/
open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Gaussian

def sourceHeatPrefactor (n : ℕ) (t : ℝ≥0) : ℝ :=
  (2 * Real.pi * (t : ℝ)) ^ (-(n : ℝ) / 2)

theorem sourceHeatPrefactor_pos (n : ℕ) (t : ℝ≥0) (ht : 0 < t) :
    0 < sourceHeatPrefactor n t := by
  apply Real.rpow_pos_of_pos
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) ht

theorem sourceHeatLaw_setIntegral (n : ℕ) (t : ℝ≥0) (ht : 0 < t)
    (I : Set (EuclideanSpace ℝ (Fin n))) (hI : MeasurableSet I)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ x in I, f x ∂sourceHeatLaw n t) =
      sourceHeatPrefactor n t * ∫ x in I, sourceHeatProfile n t x * f x := by
  have hp (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ sourceHeatKernel n t x :=
    mul_nonneg (le_of_lt (sourceHeatPrefactor_pos n t ht))
      (le_of_lt (sourceHeatProfile_bounds n t x).1)
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (sourceHeatKernel n t x)) := by
    unfold sourceHeatKernel
    fun_prop
  rw [sourceHeatLaw_density n t ht, restrict_withDensity hI,
    integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  have he : (fun x : EuclideanSpace ℝ (Fin n) =>
      (ENNReal.ofReal (sourceHeatKernel n t x)).toReal * f x) =
      fun x => sourceHeatPrefactor n t * (sourceHeatProfile n t x * f x) := by
    funext x
    rw [ENNReal.toReal_ofReal (hp x)]
    exact mul_assoc _ _ _
  rw [he]
  exact integral_const_mul (sourceHeatPrefactor n t) (fun x => sourceHeatProfile n t x * f x)

theorem sourceHeatLaw_setMass (n : ℕ) (t : ℝ≥0) (ht : 0 < t)
    (I : Set (EuclideanSpace ℝ (Fin n))) (hI : MeasurableSet I) :
    (sourceHeatLaw n t I).toReal =
      sourceHeatPrefactor n t * ∫ x in I, sourceHeatProfile n t x := by
  have hh := sourceHeatLaw_setIntegral n t ht I hI (fun _ => (1 : ℝ))
  simpa only [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one] using hh

end ProSto.Gaussian
