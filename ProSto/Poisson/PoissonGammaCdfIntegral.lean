import ProSto.Poisson.PoissonArrivalGammaDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Source `stato` (ii) to (iv): the actual Gamma CDF is the integral of its
printed polynomial-exponential density on [0,t]. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Poisson

theorem poisson_gamma_cdf_interval (rate : ℝ) (hr : 0 < rate) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    cdf (gammaMeasure ((n : ℝ)+1) rate) t =
      ∫ x in (0 : ℝ)..t, poissonArrivalGammaDensity rate n x := by
  rw [cdf_gammaMeasure_eq_lintegral (by positivity) hr,
    lintegral_Iic_eq_lintegral_Iio_add_Icc _ ht,
    lintegral_gammaPDF_of_nonpos (le_refl (0 : ℝ)), zero_add]
  have hc : Continuous (poissonArrivalGammaDensity rate n) := by
    unfold poissonArrivalGammaDensity
    fun_prop
  have hi : IntegrableOn (poissonArrivalGammaDensity rate n) (Icc 0 t) volume :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have hp : 0 ≤ᵐ[volume.restrict (Icc 0 t)] poissonArrivalGammaDensity rate n := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    unfold poissonArrivalGammaDensity
    exact mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg hr.le _) (Nat.cast_nonneg _))
      (pow_nonneg hx.1 _)) (Real.exp_nonneg _)
  have hpdf : (∫⁻ x in Icc 0 t, gammaPDF ((n : ℝ)+1) rate x) =
      ∫⁻ x in Icc 0 t, ENNReal.ofReal (poissonArrivalGammaDensity rate n x) := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact congrArg ENNReal.ofReal (poisson_gammaPDFReal_integer rate n x hx.1)
  rw [hpdf, ← ofReal_integral_eq_lintegral_ofReal hi hp,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hp)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]

end ProSto.Poisson
