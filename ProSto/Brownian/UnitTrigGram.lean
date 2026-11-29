import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Gram integrals of the real sine and cosine modes on the unit interval. -/
open MeasureTheory Real
noncomputable section
namespace ProSto.Brownian

def unitTrigAngle (n : ℤ) (x : ℝ) : ℝ := (n:ℝ)*(2*π)*x
def unitTrigCos (n : ℤ) (x : ℝ) : ℝ := cos (unitTrigAngle n x)
def unitTrigSin (n : ℤ) (x : ℝ) : ℝ := sin (unitTrigAngle n x)

@[fun_prop] theorem unitTrigCos_continuous (n : ℤ) : Continuous (unitTrigCos n) := by
  unfold unitTrigCos unitTrigAngle; fun_prop

@[fun_prop] theorem unitTrigSin_continuous (n : ℤ) : Continuous (unitTrigSin n) := by
  unfold unitTrigSin unitTrigAngle; fun_prop

theorem unitTrig_cos_mean (n : ℤ) : (∫ x in (0:ℝ)..1, unitTrigCos n x) = if n=0 then 1 else 0 := by
  by_cases hn : n=0
  · subst n
    simp [unitTrigCos,unitTrigAngle]
  · have hc : (n:ℝ)*(2*π) ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) (by positivity)
    simp only [unitTrigCos,unitTrigAngle,ite_eq_right hn]
    rw [intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos]
    have hz : sin ((n:ℝ)*(2*π)) = 0 := by
      convert sin_int_mul_pi (n*2) using 1
      push_cast
      ring
    simp [hz]

theorem unitTrig_sin_mean (n : ℤ) : (∫ x in (0:ℝ)..1, unitTrigSin n x) = 0 := by
  by_cases hn : n=0
  · subst n
    simp [unitTrigSin,unitTrigAngle]
  · have hc : (n:ℝ)*(2*π) ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) (by positivity)
    simp only [unitTrigSin,unitTrigAngle]
    rw [intervalIntegral.integral_comp_mul_left Real.sin hc, integral_sin]
    simp

private theorem angle_add (m n : ℤ) (x : ℝ) :
    unitTrigAngle (m+n) x = unitTrigAngle m x + unitTrigAngle n x := by
  simp [unitTrigAngle];ring

private theorem angle_sub (m n : ℤ) (x : ℝ) :
    unitTrigAngle (m-n) x = unitTrigAngle m x - unitTrigAngle n x := by
  simp [unitTrigAngle];ring

theorem unitTrig_cos_cos (m n : ℤ) :
    (∫ x in (0:ℝ)..1, unitTrigCos m x * unitTrigCos n x) =
      ((if m+n=0 then 1 else 0) + (if m-n=0 then 1 else 0))/2 := by
  have hh (x : ℝ) : unitTrigCos m x * unitTrigCos n x =
      (1/2:ℝ) * (unitTrigCos (m+n) x + unitTrigCos (m-n) x) := by
    unfold unitTrigCos
    rw [angle_add, angle_sub, cos_add, cos_sub]
    ring
  simp_rw [hh]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((unitTrigCos_continuous _).intervalIntegrable ..) ((unitTrigCos_continuous _).intervalIntegrable ..),
    unitTrig_cos_mean,unitTrig_cos_mean]
  ring

theorem unitTrig_sin_sin (m n : ℤ) :
    (∫ x in (0:ℝ)..1, unitTrigSin m x * unitTrigSin n x) =
      ((if m-n=0 then 1 else 0) - (if m+n=0 then 1 else 0))/2 := by
  have hh (x : ℝ) : unitTrigSin m x * unitTrigSin n x =
      (1/2:ℝ) * (unitTrigCos (m-n) x - unitTrigCos (m+n) x) := by
    unfold unitTrigCos unitTrigSin
    rw [angle_add, angle_sub, cos_add, cos_sub]
    ring
  simp_rw [hh]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    ((unitTrigCos_continuous _).intervalIntegrable ..) ((unitTrigCos_continuous _).intervalIntegrable ..),
    unitTrig_cos_mean,unitTrig_cos_mean]
  ring

theorem unitTrig_sin_cos (m n : ℤ) : (∫ x in (0:ℝ)..1, unitTrigSin m x * unitTrigCos n x) = 0 := by
  have hh (x : ℝ) : unitTrigSin m x * unitTrigCos n x =
      (1/2:ℝ) * (unitTrigSin (m+n) x + unitTrigSin (m-n) x) := by
    unfold unitTrigCos unitTrigSin
    rw [angle_add, angle_sub, sin_add, sin_sub]
    ring
  simp_rw [hh]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((unitTrigSin_continuous _).intervalIntegrable ..) ((unitTrigSin_continuous _).intervalIntegrable ..),
    unitTrig_sin_mean,unitTrig_sin_mean]
  norm_num

end ProSto.Brownian
