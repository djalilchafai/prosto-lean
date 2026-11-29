import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! The circle identification and genuine inverse stereographic map.
The rational coordinates fix the normalization and orientation; the angle
`2 arctan t` is actual unit-circle arclength on the upper semicircle. -/
open Set
noncomputable section
namespace ProSto.Poisson

def poissonStereographicIntervalCircle : Quot (AddCircle.EndpointIdent (1 : ℝ) 0) ≃ₜ Circle :=
  (AddCircle.homeoIccQuot (1 : ℝ) 0).symm.trans (AddCircle.homeomorphCircle one_ne_zero)

def poissonStereographicAngle (t : ℝ) : ℝ := 2*Real.arctan t

def poissonStereographicPoint (t : ℝ) : Circle := Circle.exp (poissonStereographicAngle t)

theorem poissonStereographicAngle_strictMono : StrictMono poissonStereographicAngle := by
  intro s t hst
  exact mul_lt_mul_of_pos_left (Real.arctan_strictMono hst) (by norm_num)

theorem poissonStereographicAngle_upper (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ poissonStereographicAngle t ∧ poissonStereographicAngle t < Real.pi := by
  have h0 := Real.arctan_nonneg.mpr ht
  have h1 := Real.arctan_lt_pi_div_two t
  constructor <;> dsimp [poissonStereographicAngle] <;> linarith

theorem poissonStereographicPoint_re (t : ℝ) :
    (poissonStereographicPoint t : ℂ).re = (1-t^2)/(1+t^2) := by
  have hc : Real.cos (2*Real.arctan t) = (1-t^2)/(1+t^2) := by
    rw [Real.cos_two_mul,Real.cos_sq_arctan]
    field_simp
    <;> ring
  change (Complex.exp ((↑(2*Real.arctan t) : ℂ)*Complex.I)).re = _
  rw [Complex.exp_ofReal_mul_I_re]
  exact hc

theorem poissonStereographicPoint_im (t : ℝ) :
    (poissonStereographicPoint t : ℂ).im = 2*t/(1+t^2) := by
  have hs : Real.sin (2*Real.arctan t) = 2*t/(1+t^2) := by
    rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
    have hh : Real.sqrt (1+t^2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp
    rw [Real.sq_sqrt (show 0 ≤ 1+t^2 by positivity)]
  change (Complex.exp ((↑(2*Real.arctan t) : ℂ)*Complex.I)).im = _
  rw [Complex.exp_ofReal_mul_I_im]
  exact hs

theorem poissonStereographic_equal_arcs :
    poissonStereographicAngle (1/3)-poissonStereographicAngle 0 =
      poissonStereographicAngle 2-poissonStereographicAngle 1 := by
  have h := Real.arctan_add (x := (1 : ℝ)) (y := 1/3) (by norm_num)
  norm_num at h
  dsimp [poissonStereographicAngle]
  rw [Real.arctan_zero,Real.arctan_one]
  linarith

end ProSto.Poisson
