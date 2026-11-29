import ProSto.Poisson.ExponentialFiniteExpectation
import Mathlib.Probability.Moments.Variance

/-! The actual exponential second moment and variance needed to derive the
nondegenerate original insurance increment variance, source model
examen-prosto-2025-2026.tex:110–119 and the critical LIL clause136–137.
The Gamma integral is the same primitive calculation as the accepted mean. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem insuranceRuinDrift_exp_second_moment {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ, x^2 ∂expMeasure r) = 2/r^2 := by
  rw [expMeasure, gammaMeasure]
  have hpdf_meas : Measurable (gammaPDF 1 r) := by
    change Measurable (fun x => ENNReal.ofReal (gammaPDFReal 1 r x))
    exact ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 r)
  have hpdf_lt_top : ∀ᵐ x ∂volume, gammaPDF 1 r x < ∞ := by
    filter_upwards with x
    simp [gammaPDF]
  rw [integral_withDensity_eq_integral_toReal_smul hpdf_meas hpdf_lt_top]
  have hpdf (x : ℝ) : (gammaPDF 1 r x).toReal =
      if 0 ≤ x then r*Real.exp (-(r*x)) else 0 := by
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, ENNReal.toReal_ofReal (by positivity)]
      simp [hx, Real.Gamma_one]
    · rw [gammaPDF_of_neg (lt_of_not_ge hx)]
      simp [hx]
  calc
    (∫ x : ℝ, (gammaPDF 1 r x).toReal • x^2 ∂volume) =
        ∫ x : ℝ, Set.indicator (Ici 0) (fun x => r*Real.exp (-(r*x))*x^2) x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hpdf]
      by_cases hx : 0 ≤ x <;> simp [hx, smul_eq_mul]
    _ = ∫ x : ℝ in Ici 0, r*Real.exp (-(r*x))*x^2 ∂volume :=
      integral_indicator measurableSet_Ici
    _ = ∫ x : ℝ in Ioi 0, r*Real.exp (-(r*x))*x^2 ∂volume :=
      integral_Ici_eq_integral_Ioi
    _ = r*(∫ x : ℝ in Ioi 0, x^2*Real.exp (-(r*x)) ∂volume) := by
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    _ = r*((1/r : ℝ)^(3:ℝ)*Real.Gamma 3) := by
      congr 1
      simpa only [show (3:ℝ)-1=2 by norm_num, Real.rpow_two] using
        (Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := r) (by norm_num) hr)
    _ = 2/r^2 := by
      norm_num [Real.Gamma_nat_eq_factorial]
      field_simp

theorem insuranceRuinDrift_exp_memLp_two {r : ℝ} (hr : 0 < r) :
    MemLp (id : ℝ → ℝ) 2 (expMeasure r) := by
  apply (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
  apply Integrable.of_integral_ne_zero
  have he := insuranceRuinDrift_exp_second_moment hr
  simpa only [Function.id_def] using he.trans_ne (ne_of_gt (by positivity : 0 < (2:ℝ)/r^2))

theorem insuranceRuinDrift_exp_variance {r : ℝ} (hr : 0 < r) :
    Var[id;expMeasure r] = 1/r^2 := by
  letI := isProbabilityMeasure_expMeasure hr
  rw [variance_eq_sub (insuranceRuinDrift_exp_memLp_two hr)]
  simp only [Function.id_def, Pi.pow_apply]
  rw [insuranceRuinDrift_exp_second_moment hr, integral_id_expMeasure hr]
  field_simp <;> ring

end ProSto.Poisson
