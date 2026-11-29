import ProSto.Poisson.OrderStatisticsUniformAdjacentDensity
import Mathlib.Probability.Distributions.Beta

/-! The polynomial beta integral used to integrate out the remaining
location coordinate of an actual adjacent pair. This is an integral
calculation, not an assumed distributional identity for the sample. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

def orderStatisticsUniformBetaPolynomial (a b : ℕ) (x : ℝ) : ℝ≥0∞ :=
  (Ioo (0 : ℝ) 1).indicator (fun x => (ENNReal.ofReal x)^a * (ENNReal.ofReal (1-x))^b) x

theorem orderStatisticsUniformBetaPolynomial_measurable (a b : ℕ) :
    Measurable (orderStatisticsUniformBetaPolynomial a b) := by
  unfold orderStatisticsUniformBetaPolynomial
  apply Measurable.indicator _ measurableSet_Ioo
  fun_prop

theorem orderStatisticsUniform_beta_factorial (a b : ℕ) :
    beta ((a : ℝ)+1) ((b : ℝ)+1) =
      ((a.factorial : ℝ) * (b.factorial : ℝ)) / ((a+b+1).factorial : ℝ) := by
  unfold beta
  rw [Real.Gamma_nat_eq_factorial,Real.Gamma_nat_eq_factorial]
  have he : (a : ℝ)+1+((b : ℝ)+1) = ((a+b+1 : ℕ) : ℝ)+1 := by push_cast; ring
  rw [he,Real.Gamma_nat_eq_factorial]

theorem orderStatisticsUniform_beta_pdf_polynomial (a b : ℕ) (x : ℝ) :
    betaPDF ((a : ℝ)+1) ((b : ℝ)+1) x =
      (ENNReal.ofReal (beta ((a : ℝ)+1) ((b : ℝ)+1)))⁻¹ *
        orderStatisticsUniformBetaPolynomial a b x := by
  classical
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · have hx0 := hx.1
    have hx1 := hx.2
    have hb := beta_pos (show 0 < (a : ℝ)+1 by positivity) (show 0 < (b : ℝ)+1 by positivity)
    rw [betaPDF_of_pos_lt_one hx.1 hx.2,orderStatisticsUniformBetaPolynomial,
      Set.indicator_of_mem hx]
    simp only [add_sub_cancel_right,Real.rpow_natCast]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_div_of_pos (beta_pos (by positivity) (by positivity))]
    simp only [ENNReal.ofReal_one,one_div,ENNReal.ofReal_pow hx.1.le,
      ENNReal.ofReal_pow (by linarith : 0 ≤ 1-x),mul_assoc]
  · rw [orderStatisticsUniformBetaPolynomial,Set.indicator_of_notMem hx]
    simp only [mul_zero]
    rcases le_or_gt x 0 with h | h
    · exact betaPDF_eq_zero_of_nonpos h
    · exact betaPDF_eq_zero_of_one_le (by by_contra hn; exact hx ⟨h,lt_of_not_ge hn⟩)

theorem orderStatisticsUniform_beta_polynomial_integral (a b : ℕ) :
    (∫⁻ x, orderStatisticsUniformBetaPolynomial a b x ∂volume) =
      ENNReal.ofReal (((a.factorial : ℝ) * (b.factorial : ℝ)) /
        ((a+b+1).factorial : ℝ)) := by
  let c := ENNReal.ofReal (beta ((a : ℝ)+1) ((b : ℝ)+1))
  have hc0 : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (beta_pos (by positivity) (by positivity))
  have hcTop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hn := lintegral_betaPDF_eq_one (α := (a : ℝ)+1) (β := (b : ℝ)+1)
    (by positivity) (by positivity)
  simp_rw [orderStatisticsUniform_beta_pdf_polynomial] at hn
  rw [lintegral_const_mul _ (orderStatisticsUniformBetaPolynomial_measurable a b)] at hn
  have hh := congrArg (fun z : ℝ≥0∞ => c*z) hn
  change c * (c⁻¹ * ∫⁻ x, orderStatisticsUniformBetaPolynomial a b x) = c*1 at hh
  rw [← mul_assoc,ENNReal.mul_inv_cancel hc0 hcTop,one_mul,mul_one] at hh
  simpa only [c,orderStatisticsUniform_beta_factorial] using hh

end ProSto.Poisson
