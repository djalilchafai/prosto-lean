import ProSto.Basics.StableDomainOfAttractionGaussianBoundaryScale
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The characteristic Gaussian limit for the actual infinite-variance
boundary law, derived from the explicit original-law remainder estimate. -/
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomainGaussianBoundaryScale_log_term (t : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)*(t/stableDomainGaussianBoundaryScale n)^2*
      Real.log (1/|t/stableDomainGaussianBoundaryScale n|)) atTop (𝓝 (t^2/2)) := by
  by_cases ht : t = 0
  · subst t
    simp
  · have hh := (stableDomainGaussianBoundaryScale_moment_ratio.sub
      (stableDomainGaussianBoundaryScale_error_ratio.const_mul (Real.log |t|))).const_mul (t^2)
    simp only [mul_zero,sub_zero] at hh
    have hv : t^2*(1/2 : ℝ) = t^2/2 := by ring
    rw [hv] at hh
    apply hh.congr'
    filter_upwards [] with n
    have ha := stableDomainGaussianBoundaryScale_pos n
    rw [abs_div,abs_of_pos ha]
    have he : 1/(|t|/stableDomainGaussianBoundaryScale n) = stableDomainGaussianBoundaryScale n/|t| := by
      field_simp
    rw [he,Real.log_div ha.ne' (abs_ne_zero.mpr ht)]
    field_simp [ha.ne']
    <;> ring

theorem stableDomainGaussianBoundaryLaw_scaled_remainder_zero (t : ℝ) :
    Tendsto (fun n : ℕ => (n : ℂ)*(charFun stableDomainGaussianBoundaryLaw (t/stableDomainGaussianBoundaryScale n)-
      ((1-(t/stableDomainGaussianBoundaryScale n)^2*Real.log (1/|t/stableDomainGaussianBoundaryScale n|) : ℝ) : ℂ)))
      atTop (𝓝 0) := by
  have hz : Tendsto (fun n => t/stableDomainGaussianBoundaryScale n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop stableDomainGaussianBoundaryScale_tendsto
  have hb : ∀ᶠ n : ℕ in atTop, |t/stableDomainGaussianBoundaryScale n| ≤ 1 := by
    have he := hz.norm.eventually (gt_mem_nhds (show ‖(0 : ℝ)‖ < 1 by norm_num))
    filter_upwards [he] with n hn
    simpa only [Real.norm_eq_abs] using hn.le
  have hbound := stableDomainGaussianBoundaryScale_error_ratio.const_mul ((2*Real.exp 1+2)*t^2)
  simp only [mul_zero] at hbound
  apply squeeze_zero_norm' ?_ hbound
  filter_upwards [hb] with n hn
  rw [norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left
    (stableDomainGaussianBoundaryLaw_characteristic_remainder _ hn) (Nat.cast_nonneg n)).trans_eq
  have ha := stableDomainGaussianBoundaryScale_pos n
  field_simp [ha.ne']
  <;> ring

theorem stableDomainGaussianBoundaryLaw_characteristic_exponent_limit (t : ℝ) :
    Tendsto (fun n : ℕ => (n : ℂ)*(charFun stableDomainGaussianBoundaryLaw
      (t/stableDomainGaussianBoundaryScale n)-1)) atTop (𝓝 (-((t^2/2 : ℝ) : ℂ))) := by
  have hr := stableDomainGaussianBoundaryLaw_scaled_remainder_zero t
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp (stableDomainGaussianBoundaryScale_log_term t)
  have hh := hr.sub ht
  simp only [zero_sub] at hh
  apply hh.congr'
  filter_upwards [] with n
  dsimp only [Function.comp_def]
  push_cast
  ring

theorem stableDomainGaussianBoundaryLaw_characteristic_power_limit (t : ℝ) :
    Tendsto (fun n : ℕ => (charFun stableDomainGaussianBoundaryLaw
      (t/stableDomainGaussianBoundaryScale n))^n) atTop
      (𝓝 (Complex.exp (-((t^2/2 : ℝ) : ℂ)))) := by
  have hh := Complex.tendsto_one_add_pow_exp_of_tendsto
    (stableDomainGaussianBoundaryLaw_characteristic_exponent_limit t)
  simpa only [add_sub_cancel] using hh

end ProSto.Basics
