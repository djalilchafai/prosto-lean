import ProSto.Poisson.OrderStatisticsUniformGapDistribution

/-! The archive's nonuniformity and increasing small-gap bias, stated as
strict comparisons of actual distribution functions, not of pdf heights. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem orderStatisticsUniform_gap_cdf (n : ℕ) (hn : 0 < n) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (orderStatisticsUniformGapMeasure n).real (Iic w) = 1-(1-w)^n := by
  letI : Fact (0 < n) := ⟨hn⟩
  have h := measureReal_compl (μ := orderStatisticsUniformGapMeasure n)
    (s := Ioi w) measurableSet_Ioi
  simpa only [compl_Ioi,measureReal_def,measure_univ,ENNReal.toReal_one,
    orderStatisticsUniform_gap_tail n hn w hw0 hw1,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hw1) n)] using h

theorem orderStatisticsUniform_gap_small_value_bias (m n : ℕ) (hm : 0 < m)
    (hmn : m < n) (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1) :
    (orderStatisticsUniformGapMeasure m).real (Iic w) <
      (orderStatisticsUniformGapMeasure n).real (Iic w) := by
  rw [orderStatisticsUniform_gap_cdf m hm w hw0.le hw1.le,
    orderStatisticsUniform_gap_cdf n (lt_trans hm hmn) w hw0.le hw1.le]
  have h := pow_lt_pow_right_of_lt_one₀ (show 0 < 1-w by linarith)
    (show 1-w < 1 by linarith) hmn
  linarith

theorem orderStatisticsUniform_unit_uniform_tail (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    poissonUniformIntervalLaw 1 (Ioi w) = ENNReal.ofReal (1-w) := by
  rw [poissonUniformIntervalLaw,ProbabilityTheory.cond,Measure.smul_apply,
    Measure.restrict_apply measurableSet_Ioi]
  have he : Ioi w ∩ Ioo (0 : ℝ) 1 = Ioo w 1 := by
    ext x
    constructor
    · rintro ⟨hx,hh⟩; exact ⟨hx,hh.2⟩
    · intro hx; exact ⟨hx.1,lt_of_le_of_lt hw0 hx.1,hx.2⟩
  rw [he]
  simp only [Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,inv_one,one_smul]

theorem orderStatisticsUniform_gap_nonuniform (n : ℕ) (hn : 2 ≤ n) :
    orderStatisticsUniformGapMeasure n ≠ poissonUniformIntervalLaw 1 := by
  have hstrict : orderStatisticsUniformGapMeasure n (Ioi (1/2 : ℝ)) <
      poissonUniformIntervalLaw 1 (Ioi (1/2 : ℝ)) := by
    rw [orderStatisticsUniform_gap_tail n (by omega) (1/2) (by norm_num) (by norm_num),
      orderStatisticsUniform_unit_uniform_tail (1/2) (by norm_num) (by norm_num)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    have h := pow_lt_pow_right_of_lt_one₀ (show (0 : ℝ) < 1-1/2 by norm_num)
      (show (1 : ℝ)-1/2 < 1 by norm_num) (show 1<n by omega)
    simpa only [pow_one] using h
  intro he
  rw [he] at hstrict
  exact lt_irrefl _ hstrict

end ProSto.Poisson
