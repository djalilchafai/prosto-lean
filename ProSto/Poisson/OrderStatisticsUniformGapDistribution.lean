import ProSto.Poisson.OrderStatisticsUniformGapPrimitive

/-! Normalization and the actual tail probabilities of the gap law. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

def orderStatisticsUniformGapMeasure (n : ℕ) : Measure ℝ :=
  volume.withDensity (orderStatisticsUniformGapDensity n)

theorem orderStatisticsUniform_gap_density_integral (n : ℕ) (l r : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    (∫⁻ x in Ioo l r, (n : ℝ≥0∞)*(ENNReal.ofReal (1-x))^(n-1) ∂volume) =
      ENNReal.ofReal ((1-l)^n-(1-r)^n) := by
  calc
    _ = ∫⁻ x in Ioo l r, ENNReal.ofReal ((n : ℝ)*(1-x)^(n-1)) ∂volume := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro x hx
      change (n : ℝ≥0∞)*(ENNReal.ofReal (1-x))^(n-1) = ENNReal.ofReal ((n : ℝ)*(1-x)^(n-1))
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (show 0 ≤ 1-x by linarith [hx.2])]
    _ = _ := orderStatisticsUniform_gap_polynomial_integral n l r hl hlr hr

instance orderStatisticsUniformGapMeasure_probability (n : ℕ) [Fact (0 < n)] :
    IsProbabilityMeasure (orderStatisticsUniformGapMeasure n) := by
  constructor
  rw [orderStatisticsUniformGapMeasure,withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [orderStatisticsUniformGapDensity,lintegral_indicator measurableSet_Ioo,
    orderStatisticsUniform_gap_density_integral n 0 1 (by norm_num) (by norm_num) (by norm_num)]
  simp [Nat.ne_of_gt (Fact.out : 0 < n)]

theorem orderStatisticsUniform_gap_tail (n : ℕ) (hn : 0 < n) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    orderStatisticsUniformGapMeasure n (Ioi w) = ENNReal.ofReal ((1-w)^n) := by
  rw [orderStatisticsUniformGapMeasure,withDensity_apply _ measurableSet_Ioi,
    orderStatisticsUniformGapDensity,lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo]
  have he : Ioo (0 : ℝ) 1 ∩ Ioi w = Ioo w 1 := by
    ext x
    constructor
    · rintro ⟨hx,hwx⟩; exact ⟨hwx,hx.2⟩
    · intro hx; exact ⟨⟨lt_of_le_of_lt hw0 hx.1,hx.2⟩,hx.1⟩
  rw [he,orderStatisticsUniform_gap_density_integral n w 1 hw0 hw1 (by norm_num)]
  simp [Nat.ne_of_gt hn]

end ProSto.Poisson
