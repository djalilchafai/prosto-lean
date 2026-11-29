import ProSto.Basics.StableLevyMeasureBasic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Actual small-jump second moments of the power-law Lévy measures.
Finiteness is derived exactly for `α<2`, with no extra moment on the
original iid increments. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_power_small_integral (β r : ℝ) (hβ : -1 < β) (hr : 0 < r) :
    (∫⁻ x in Ioo (0 : ℝ) r, ENNReal.ofReal (x^β) ∂volume) =
      ENNReal.ofReal (r^(β+1)/(β+1)) := by
  have hi : IntegrableOn (fun x : ℝ => x^β) (Ioo 0 r) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mpr hβ
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) r)] (fun x : ℝ => x^β) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact rpow_nonneg hx.1.le β
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
  congr 1
  have he := integral_rpow (a := 0) (b := r) (Or.inl hβ)
  rw [intervalIntegral.integral_of_le hr.le,integral_Ioc_eq_integral_Ioo] at he
  simpa only [zero_rpow (show β+1 ≠ 0 by linarith),sub_zero] using he

theorem stableLevyPositiveMeasure_small_second_moment (α c r : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hc : 0 ≤ c) (hr : 0 < r) :
    (∫⁻ x in Ioo (0 : ℝ) r, ENNReal.ofReal (x^2) ∂stableLevyPositiveMeasure α c) =
      ENNReal.ofReal ((α*c/(2-α))*r^(2-α)) := by
  rw [stableLevyPositiveMeasure,setLIntegral_withDensity_eq_setLIntegral_mul volume
    (stableLevyPositiveDensity_measurable α c) (by fun_prop) measurableSet_Ioo]
  calc
    _ = ∫⁻ x in Ioo (0 : ℝ) r, ENNReal.ofReal (α*c)*ENNReal.ofReal (x^(1-α)) ∂volume := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have hx0 : 0 < x := hx.1
      change (stableLevyPositiveDensity α c x)*ENNReal.ofReal (x^2) =
        ENNReal.ofReal (α*c)*ENNReal.ofReal (x^(1-α))
      rw [stableLevyPositiveDensity,ite_eq_left hx.1,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg hα.le hc)]
      congr 1
      rw [show (α*c*x^(-(α+1)))*x^2 = α*c*(x^(-(α+1))*x^2) by ring,
        ← rpow_natCast x 2,← rpow_add hx.1]
      congr 1
      ring
    _ = ENNReal.ofReal (α*c)*ENNReal.ofReal (r^((1-α)+1)/((1-α)+1)) := by
      rw [lintegral_const_mul _ (by fun_prop),stableLevy_power_small_integral (1-α) r (by linarith) hr]
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hα.le hc)]
      congr 1
      rw [show (1-α)+1 = 2-α by ring]
      ring

end ProSto.Basics
