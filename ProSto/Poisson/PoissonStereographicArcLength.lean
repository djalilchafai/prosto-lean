import ProSto.Poisson.PoissonStereographicCircleArcs
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual arclength, calculated by integrating the speed of the genuine
complex-valued inverse-stereographic curve. -/
open MeasureTheory Set
noncomputable section
namespace ProSto.Poisson

theorem poissonStereographicAngle_hasDerivAt (t : ℝ) :
    HasDerivAt poissonStereographicAngle (2/(1+t^2)) t := by
  change HasDerivAt (fun u : ℝ => 2*Real.arctan u) (2/(1+t^2)) t
  simpa only [div_eq_mul_inv,one_mul,mul_comm,mul_left_comm,mul_assoc] using
    (Real.hasDerivAt_arctan t).const_mul 2

theorem poissonStereographicPoint_hasDerivAt (t : ℝ) :
    HasDerivAt (fun u : ℝ => (poissonStereographicPoint u : ℂ))
      ((poissonStereographicPoint t : ℂ)*(((2/(1+t^2) : ℝ) : ℂ)*Complex.I)) t := by
  have h := (((poissonStereographicAngle_hasDerivAt t).ofReal_comp).mul_const Complex.I).cexp
  simpa only [poissonStereographicPoint,Circle.coe_exp] using h

theorem poissonStereographicPoint_speed (t : ℝ) :
    ‖deriv (fun u : ℝ => (poissonStereographicPoint u : ℂ)) t‖ = 2/(1+t^2) := by
  rw [(poissonStereographicPoint_hasDerivAt t).deriv,norm_mul,norm_mul]
  simp only [Circle.norm_coe,Complex.norm_real,Complex.norm_I,mul_one,one_mul,
    Real.norm_eq_abs,abs_of_pos (show 0 < (2 : ℝ)/(1+t^2) by positivity)]

def poissonStereographicArcLength (s t : ℝ) : ℝ :=
  ∫ u in Icc s t, ‖deriv (fun u : ℝ => (poissonStereographicPoint u : ℂ)) u‖

theorem poissonStereographicArcLength_eq (s t : ℝ) (hst : s ≤ t) :
    poissonStereographicArcLength s t = poissonStereographicAngle t-poissonStereographicAngle s := by
  unfold poissonStereographicArcLength
  simp_rw [poissonStereographicPoint_speed]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hst]
  have hc : Continuous (fun u : ℝ => 2/(1+u^2)) :=
    Continuous.div continuous_const (continuous_const.add (continuous_pow 2))
      (fun u => (by positivity : (1:ℝ) + u ^ 2 ≠ 0))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => poissonStereographicAngle_hasDerivAt u) (hc.intervalIntegrable s t)

theorem poissonStereographic_actual_equal_arclength :
    poissonStereographicArcLength 0 (1/3) = poissonStereographicArcLength 1 2 := by
  rw [poissonStereographicArcLength_eq 0 (1/3) (by norm_num),
    poissonStereographicArcLength_eq 1 2 (by norm_num)]
  exact poissonStereographic_equal_arcs

end ProSto.Poisson
