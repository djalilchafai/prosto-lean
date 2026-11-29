import ProSto.Basics.StableLevySmallJumpSecondMoment

/-! Actual asymmetric Lévy tails and atomlessness at zero, including
one-sided endpoints. Finiteness away from zero is derived explicitly. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

instance stableLevyPositiveMeasure_sigmaFinite (α c : ℝ) :
    SigmaFinite (stableLevyPositiveMeasure α c) := by
  apply SigmaFinite.withDensity_of_ne_top'
  intro x
  unfold stableLevyPositiveDensity
  split_ifs <;> simp

instance stableLevyJumpMeasure_sfinite (α p : ℝ) : SFinite (stableLevyJumpMeasure α p) := by
  unfold stableLevyJumpMeasure
  infer_instance

theorem stableLevyPositiveMeasure_nonpositive_zero (α c : ℝ) :
    stableLevyPositiveMeasure α c (Iic 0) = 0 := by
  rw [stableLevyPositiveMeasure,withDensity_apply _ measurableSet_Iic]
  apply setLIntegral_eq_zero measurableSet_Iic
  intro x hx
  change x ≤ 0 at hx
  simp only [stableLevyPositiveDensity,ite_eq_right (not_lt.mpr hx),Pi.zero_apply]

theorem stableLevyPositiveMeasure_negative_tail_zero (α c r : ℝ) (hr : 0 ≤ r) :
    stableLevyPositiveMeasure α c (Iio (-r)) = 0 := by
  apply measure_mono_null _ (stableLevyPositiveMeasure_nonpositive_zero α c)
  intro x hx
  change x < -r at hx
  change x ≤ 0
  linarith

theorem stableLevyJumpMeasure_positive_tail (α p r : ℝ)
    (hα : 0 < α) (hp : 0 ≤ p) (hr : 0 < r) :
    stableLevyJumpMeasure α p (Ioi r) = ENNReal.ofReal (p*r^(-α)) := by
  have he : (fun x : ℝ => -x) ⁻¹' Ioi r = Iio (-r) := by
    ext x
    change r < -x ↔ x < -r
    constructor <;> intro h <;> linarith
  rw [stableLevyJumpMeasure,Measure.add_apply,
    Measure.map_apply measurable_neg measurableSet_Ioi,he,
    stableLevyPositiveMeasure_tail α p r hα hp hr,
    stableLevyPositiveMeasure_negative_tail_zero α (1-p) r hr.le,add_zero]

theorem stableLevyJumpMeasure_negative_tail (α p r : ℝ)
    (hα : 0 < α) (hp : p ≤ 1) (hr : 0 < r) :
    stableLevyJumpMeasure α p (Iio (-r)) = ENNReal.ofReal ((1-p)*r^(-α)) := by
  have he : (fun x : ℝ => -x) ⁻¹' Iio (-r) = Ioi r := by
    ext x
    change -x < -r ↔ r < x
    constructor <;> intro h <;> linarith
  rw [stableLevyJumpMeasure,Measure.add_apply,
    Measure.map_apply measurable_neg measurableSet_Iio,he,
    stableLevyPositiveMeasure_tail α (1-p) r hα (sub_nonneg.mpr hp) hr,
    stableLevyPositiveMeasure_negative_tail_zero α p r hr.le,zero_add]

theorem stableLevyJumpMeasure_absolute_tail (α p r : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 0 < r) :
    stableLevyJumpMeasure α p {x : ℝ | r < |x|} = ENNReal.ofReal (r^(-α)) := by
  have he : {x : ℝ | r < |x|} = Ioi r ∪ Iio (-r) := by
    ext x
    simp only [mem_setOf_eq,mem_union,mem_Ioi,mem_Iio]
    rw [lt_abs]
    constructor <;> intro h <;> rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hd : Disjoint (Ioi r) (Iio (-r)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    change r < x at hx
    change x < -r at hy
    linarith
  rw [he,measure_union hd measurableSet_Iio,
    stableLevyJumpMeasure_positive_tail α p r hα hp0 hr,
    stableLevyJumpMeasure_negative_tail α p r hα hp1 hr,
    ← ENNReal.ofReal_add (mul_nonneg hp0 (rpow_pos_of_pos hr _).le)
      (mul_nonneg (sub_nonneg.mpr hp1) (rpow_pos_of_pos hr _).le)]
  congr 1
  ring

theorem stableLevyJumpMeasure_singleton (α p x : ℝ) :
    stableLevyJumpMeasure α p {x} = 0 := by
  have he : (fun y : ℝ => -y) ⁻¹' {x} = {-x} := by
    ext y
    simp
  rw [stableLevyJumpMeasure,Measure.add_apply,
    Measure.map_apply measurable_neg (measurableSet_singleton x),he,
    stableLevyPositiveMeasure_singleton,stableLevyPositiveMeasure_singleton,add_zero]

theorem stableLevyJumpMeasure_outside_finite (α p r : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 0 < r) :
    stableLevyJumpMeasure α p {x : ℝ | r < |x|} < ⊤ := by
  rw [stableLevyJumpMeasure_absolute_tail α p r hα hp0 hp1 hr]
  exact ENNReal.ofReal_lt_top

end ProSto.Basics
