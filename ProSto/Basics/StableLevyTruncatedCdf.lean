import ProSto.Basics.StableLevyTruncatedJumpLaw
import ProSto.Basics.StableDomainOfAttractionRestrictedCdfLimit

/-! Actual CDF of the power-law jump measure restricted away from zero,
matched to the original-law tail-derived CDF limit. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyTruncatedJumpMeasure_positive_tail (α p ε r : ℝ) (hεr : ε ≤ r) :
    stableLevyTruncatedJumpMeasure α p ε (Ioi r) = stableLevyJumpMeasure α p (Ioi r) := by
  rw [stableLevyTruncatedJumpMeasure,Measure.restrict_apply measurableSet_Ioi]
  congr 1
  apply inter_eq_left.mpr
  intro x hx
  exact (lt_of_le_of_lt hεr hx).trans_le (le_abs_self x)

theorem stableLevyTruncatedJumpMeasure_negative_tail (α p ε r : ℝ) (hεr : ε ≤ r) :
    stableLevyTruncatedJumpMeasure α p ε (Iio (-r)) = stableLevyJumpMeasure α p (Iio (-r)) := by
  rw [stableLevyTruncatedJumpMeasure,Measure.restrict_apply measurableSet_Iio]
  congr 1
  apply inter_eq_left.mpr
  intro x hx
  change x < -r at hx
  exact (lt_of_le_of_lt hεr (by linarith : r < -x)).trans_le (neg_le_abs x)

theorem stableLevyTruncatedJumpMeasure_positive_real (α p ε r : ℝ)
    (hα : 0 < α) (hp : 0 ≤ p) (hr : 0 < r) (hεr : ε ≤ r) :
    (stableLevyTruncatedJumpMeasure α p ε).real (Ioi r) = p*r^(-α) := by
  rw [measureReal_def,stableLevyTruncatedJumpMeasure_positive_tail α p ε r hεr,
    stableLevyJumpMeasure_positive_tail α p r hα hp hr,
    ENNReal.toReal_ofReal (mul_nonneg hp (rpow_pos_of_pos hr _).le)]

theorem stableLevyTruncatedJumpMeasure_negative_real (α p ε r : ℝ)
    (hα : 0 < α) (hp : p ≤ 1) (hr : 0 < r) (hεr : ε ≤ r) :
    (stableLevyTruncatedJumpMeasure α p ε).real (Iio (-r)) = (1-p)*r^(-α) := by
  rw [measureReal_def,stableLevyTruncatedJumpMeasure_negative_tail α p ε r hεr,
    stableLevyJumpMeasure_negative_tail α p r hα hp hr,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hp) (rpow_pos_of_pos hr _).le)]

theorem stableLevyTruncatedJumpMeasure_cdf (α p ε x : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    (stableLevyTruncatedJumpMeasure α p ε).real (Iic x) =
      stableDomainRestrictedLimitCdf α p ε x := by
  let Q := stableLevyTruncatedJumpMeasure α p ε
  letI := stableLevyTruncatedJumpMeasure_finite α p ε hα hp0 hp1 hε
  have hQ : Q.restrict {y : ℝ | ε < |y|} = Q := by
    change ((stableLevyJumpMeasure α p).restrict {y : ℝ | ε < |y|}).restrict _ = _
    rw [Measure.restrict_restrict (by measurability),inter_self]
    rfl
  by_cases hx : x < -ε
  · have hh := stableDomain_restricted_cdf_lower Q ε x hx
    rw [hQ] at hh
    have hx0 : 0 < -x := by linarith
    have ht := stableLevyTruncatedJumpMeasure_negative_real α p ε (-x) hα hp1 hx0 (by linarith)
    simp only [neg_neg] at ht
    have hz : Q.real {x} = 0 := by
      have hz : Q {x} = 0 := le_antisymm
        ((Measure.restrict_apply_le _ _).trans_eq (stableLevyJumpMeasure_singleton α p x)) bot_le
      rw [measureReal_def]
      rw [hz,ENNReal.toReal_zero]
    simpa only [Q,ht,hz,add_zero,stableDomainRestrictedLimitCdf,ite_eq_left hx] using hh
  · by_cases hx1 : x ≤ ε
    · have hh := stableDomain_restricted_cdf_middle Q ε x (le_of_not_gt hx) hx1
      rw [hQ,stableLevyTruncatedJumpMeasure_negative_real α p ε ε hα hp1 hε le_rfl] at hh
      simpa only [stableDomainRestrictedLimitCdf,ite_eq_right hx,ite_eq_left hx1] using hh
    · have hxp : ε < x := lt_of_not_ge hx1
      have hh := stableDomain_restricted_cdf_upper Q ε x hε hxp
      rw [hQ,stableLevyTruncatedJumpMeasure_negative_real α p ε ε hα hp1 hε le_rfl,
        stableLevyTruncatedJumpMeasure_positive_real α p ε ε hα hp0 hε le_rfl,
        stableLevyTruncatedJumpMeasure_positive_real α p ε x hα hp0 (hε.trans hxp) hxp.le] at hh
      simp only [stableDomainRestrictedLimitCdf,ite_eq_right hx,ite_eq_right hx1]
      rw [hh]
      ring

end ProSto.Basics
