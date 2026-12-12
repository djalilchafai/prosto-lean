import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The latitude density of spherical area is proportional to cos(φ). Its
normalization and its unnormalized sin²(φ) moment give the longitudinal wedge
an exact mean of 1/3 in the transverse coordinate. -/

open MeasureTheory Set
open scoped ENNReal

namespace ProSto.Conditioning.SphereSameCAngularMoments

private noncomputable abbrev latitudes := Ioo (-(Real.pi / 2)) (Real.pi / 2)

private theorem integral_latitudes (f : ℝ → ℝ) :
    (∫ φ in latitudes, f φ) = ∫ φ in -(Real.pi / 2)..Real.pi / 2, f φ := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]

private theorem cos_pos {φ : ℝ} (hφ : φ ∈ latitudes) : 0 < Real.cos φ :=
  Real.cos_pos_of_mem_Ioo (by simpa only [neg_div] using hφ)

/-- Mass of the latitude factor of spherical area. -/
theorem integral_cos : (∫ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2), Real.cos φ) = 2 := by
  rw [integral_latitudes, _root_.integral_cos]
  norm_num [Real.sin_neg, Real.sin_pi_div_two]

/-- Unnormalized squared height moment for y = sin(φ). -/
theorem integral_cos_mul_sin_sq :
    (∫ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2), Real.cos φ * Real.sin φ ^ 2) = 2/3 := by
  rw [integral_latitudes]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Real.sin t ^ 3 / 3)]
  · norm_num [Real.sin_neg, Real.sin_pi_div_two]
  · intro t _
    convert ((Real.hasDerivAt_sin t).pow 3).div_const 3 using 1
    ring
  · exact (by fun_prop : Continuous (fun t : ℝ => Real.cos t * Real.sin t ^ 2)).intervalIntegrable _ _

private theorem lintegral_latitudes (f : ℝ → ℝ) (hc : Continuous f)
    (hn : ∀ φ ∈ latitudes, 0 ≤ f φ) :
    (∫⁻ φ in latitudes, ENNReal.ofReal (f φ)) =
      ENNReal.ofReal (∫ φ in latitudes, f φ) := by
  apply (ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) _).symm
  exact (ae_restrict_mem measurableSet_Ioo).mono hn

theorem lintegral_cos : (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
    ENNReal.ofReal (Real.cos φ)) = 2 := by
  rw [lintegral_latitudes _ Real.continuous_cos (fun _ h => (cos_pos h).le), integral_cos]
  norm_num

theorem lintegral_cos_mul_sin_sq :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ENNReal.ofReal (Real.cos φ) * ENNReal.ofReal (Real.sin φ ^ 2)) = 2/3 := by
  calc
    _ = ∫⁻ φ in latitudes, ENNReal.ofReal (Real.cos φ * Real.sin φ ^ 2) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro φ hφ
      exact (ENNReal.ofReal_mul (cos_pos hφ).le).symm
    _ = _ := by
      rw [lintegral_latitudes _ (by fun_prop) (fun φ hφ => mul_nonneg (cos_pos hφ).le (sq_nonneg _)),
        integral_cos_mul_sin_sq, ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num

end ProSto.Conditioning.SphereSameCAngularMoments
