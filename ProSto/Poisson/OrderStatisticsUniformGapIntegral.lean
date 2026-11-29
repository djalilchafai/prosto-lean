import ProSto.Poisson.OrderStatisticsUniformScaledBetaIntegral

/-! Integrating the actual adjacent-pair density along the location
coordinate. The resulting gap density depends only on the sample size. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

def orderStatisticsUniformGapDensity (n : ℕ) : ℝ → ℝ≥0∞ :=
  (Ioo (0 : ℝ) 1).indicator (fun w => (n : ℝ≥0∞)*(ENNReal.ofReal (1-w))^(n-1))

theorem orderStatisticsUniform_gap_factorial_coefficient (a b : ℕ) :
    ((a+(b+2)).factorial : ℝ≥0∞) * (a.factorial : ℝ≥0∞)⁻¹ * (b.factorial : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal (((a.factorial : ℝ)*(b.factorial : ℝ))/((a+b+1).factorial : ℝ)) =
      (a+(b+2) : ℕ) := by
  have ha : (0 : ℝ) < (a.factorial : ℝ) := by positivity
  have hb : (0 : ℝ) < (b.factorial : ℝ) := by positivity
  have hm : (0 : ℝ) < ((a+b+1).factorial : ℝ) := by positivity
  have he : (a+(b+2)).factorial = (a+(b+2))*(a+b+1).factorial := by
    convert Nat.factorial_succ (a+b+1) using 1 <;> omega
  have hr : ((a+(b+2)).factorial : ℝ) / (a.factorial : ℝ) / (b.factorial : ℝ) *
      (((a.factorial : ℝ)*(b.factorial : ℝ))/((a+b+1).factorial : ℝ)) = (a+(b+2) : ℕ) := by
    rw [he,Nat.cast_mul]
    field_simp
    <;> ring
  have hh := congrArg ENNReal.ofReal hr
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_div_of_pos hb,
    ENNReal.ofReal_div_of_pos ha] at hh
  simpa only [ENNReal.ofReal_natCast,div_eq_mul_inv] using hh

theorem orderStatisticsUniform_gap_slice (a b : ℕ) (w : ℝ) :
    (∫⁻ x : ℝ, orderStatisticsUniformAdjacentDensity a b (x,x+w) ∂volume) =
      orderStatisticsUniformGapDensity (a+(b+2)) w := by
  classical
  let c : ℝ≥0∞ := ((a+(b+2)).factorial : ℝ≥0∞) *
    (a.factorial : ℝ≥0∞)⁻¹ * (b.factorial : ℝ≥0∞)⁻¹
  by_cases hw : w ∈ Ioo (0 : ℝ) 1
  · have hw0 := hw.1
    have hw1 := hw.2
    have he (x : ℝ) : orderStatisticsUniformAdjacentDensity a b (x,x+w) =
        c * orderStatisticsUniformScaledBetaPolynomial a b (1-w) x := by
      have hmem : (x,x+w) ∈ orderStatisticsUniformPairSupport ↔ x ∈ Ioo (0 : ℝ) (1-w) := by
        change (0<x ∧ x<x+w ∧ x+w<1) ↔ (0<x ∧ x<1-w)
        constructor <;> rintro h <;> constructor <;> try linarith [h.1,h.2.1,h.2.2]
        · exact h.1
        · constructor <;> linarith [h.1,h.2]
      by_cases hx : x ∈ Ioo (0 : ℝ) (1-w)
      · rw [orderStatisticsUniformAdjacentDensity,Set.indicator_of_mem (hmem.mpr hx),
          orderStatisticsUniformScaledBetaPolynomial,Set.indicator_of_mem hx]
        have hr : 1-(x+w) = (1-w)-x := by ring
        rw [hr]
        simp only [c,div_eq_mul_inv]
        ac_rfl
      · rw [orderStatisticsUniformAdjacentDensity,Set.indicator_of_notMem (fun h => hx (hmem.mp h)),
          orderStatisticsUniformScaledBetaPolynomial,Set.indicator_of_notMem hx,mul_zero]
    simp_rw [he]
    rw [lintegral_const_mul _ (orderStatisticsUniformScaledBetaPolynomial_measurable a b (1-w)),
      orderStatisticsUniform_scaled_beta_integral a b (1-w) (by linarith)]
    have hcoef := orderStatisticsUniform_gap_factorial_coefficient a b
    rw [orderStatisticsUniformGapDensity,Set.indicator_of_mem hw]
    have hn : a+(b+2)-1 = a+b+1 := by omega
    rw [hn]
    calc
      _ = (c * ENNReal.ofReal (((a.factorial : ℝ)*(b.factorial : ℝ))/((a+b+1).factorial : ℝ))) *
          (ENNReal.ofReal (1-w))^(a+b+1) := by ac_rfl
      _ = _ := by rw [show c * ENNReal.ofReal (((a.factorial : ℝ)*(b.factorial : ℝ))/((a+b+1).factorial : ℝ)) = (a+(b+2) : ℕ) from hcoef]
  · rw [orderStatisticsUniformGapDensity,Set.indicator_of_notMem hw]
    have hz (x : ℝ) : (x,x+w) ∉ orderStatisticsUniformPairSupport := by
      rintro ⟨hx,hxy,hy⟩
      apply hw
      constructor <;> linarith
    simp only [orderStatisticsUniformAdjacentDensity,Set.indicator_of_notMem (hz _),lintegral_zero]

end ProSto.Poisson
