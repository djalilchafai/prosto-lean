import ProSto.Poisson.OrderStatisticsUniformBetaIntegral

/-! The polynomial beta integral on an arbitrary positive interval,
derived by an actual Lebesgue change of scale. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

def orderStatisticsUniformScaledBetaPolynomial (a b : ℕ) (L x : ℝ) : ℝ≥0∞ :=
  (Ioo (0 : ℝ) L).indicator (fun x => (ENNReal.ofReal x)^a * (ENNReal.ofReal (L-x))^b) x

theorem orderStatisticsUniformScaledBetaPolynomial_measurable (a b : ℕ) (L : ℝ) :
    Measurable (orderStatisticsUniformScaledBetaPolynomial a b L) := by
  unfold orderStatisticsUniformScaledBetaPolynomial
  apply Measurable.indicator _ measurableSet_Ioo
  fun_prop

theorem orderStatisticsUniform_lintegral_scale (L : ℝ) (hL : 0 < L)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂volume) = ENNReal.ofReal L * ∫⁻ x, f (L*x) ∂volume := by
  have he := congrArg (fun μ : Measure ℝ => ∫⁻ x, f x ∂μ)
    (Real.smul_map_volume_mul_left hL.ne')
  simpa only [lintegral_smul_measure,lintegral_map hf (measurable_const_mul L),
    abs_of_pos hL,smul_eq_mul] using he.symm

theorem orderStatisticsUniform_scaled_beta_polynomial (a b : ℕ) (L : ℝ)
    (hL : 0 < L) (x : ℝ) :
    orderStatisticsUniformScaledBetaPolynomial a b L (L*x) =
      (ENNReal.ofReal L)^(a+b) * orderStatisticsUniformBetaPolynomial a b x := by
  classical
  have he : L*x ∈ Ioo (0 : ℝ) L ↔ x ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · rintro ⟨hx0,hx1⟩
      constructor <;> nlinarith
    · rintro ⟨hx0,hx1⟩
      constructor <;> nlinarith
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [orderStatisticsUniformScaledBetaPolynomial,orderStatisticsUniformBetaPolynomial,
      Set.indicator_of_mem (he.mpr hx),Set.indicator_of_mem hx]
    have hr : L-L*x = L*(1-x) := by ring
    rw [hr,ENNReal.ofReal_mul hL.le,ENNReal.ofReal_mul hL.le,mul_pow,mul_pow,pow_add]
    ac_rfl
  · rw [orderStatisticsUniformScaledBetaPolynomial,orderStatisticsUniformBetaPolynomial,
      Set.indicator_of_notMem (fun hh => hx (he.mp hh)),Set.indicator_of_notMem hx,mul_zero]

theorem orderStatisticsUniform_scaled_beta_integral (a b : ℕ) (L : ℝ) (hL : 0 < L) :
    (∫⁻ x, orderStatisticsUniformScaledBetaPolynomial a b L x ∂volume) =
      (ENNReal.ofReal L)^(a+b+1) * ENNReal.ofReal
        (((a.factorial : ℝ)*(b.factorial : ℝ))/((a+b+1).factorial : ℝ)) := by
  rw [orderStatisticsUniform_lintegral_scale L hL _
    (orderStatisticsUniformScaledBetaPolynomial_measurable a b L)]
  simp_rw [orderStatisticsUniform_scaled_beta_polynomial a b L hL]
  rw [lintegral_const_mul _ (orderStatisticsUniformBetaPolynomial_measurable a b),
    orderStatisticsUniform_beta_polynomial_integral,pow_succ]
  ac_rfl

end ProSto.Poisson
