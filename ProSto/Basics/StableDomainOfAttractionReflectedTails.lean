import ProSto.Basics.StableDomainOfAttractionActualTails

/-! Actual positive/negative tails under reflection. -/
open MeasureTheory Set
noncomputable section
namespace ProSto.Basics

theorem stableDomain_reflected_positive_tail (μ : Measure ℝ) (x : ℝ) :
    stableDomainPositiveTail (μ.map (fun y : ℝ => -y)) x = stableDomainNegativeTail μ x := by
  have hm : Measurable (fun y : ℝ => -y) := measurable_neg
  unfold stableDomainPositiveTail stableDomainNegativeTail
  rw [measureReal_def,measureReal_def,Measure.map_apply hm measurableSet_Ioi]
  congr 1
  congr 1
  ext y
  change x < -y ↔ y < -x
  constructor <;> intro h <;> linarith

theorem stableDomain_reflected_negative_tail (μ : Measure ℝ) (x : ℝ) :
    stableDomainNegativeTail (μ.map (fun y : ℝ => -y)) x = stableDomainPositiveTail μ x := by
  have hm : Measurable (fun y : ℝ => -y) := measurable_neg
  unfold stableDomainPositiveTail stableDomainNegativeTail
  rw [measureReal_def,measureReal_def,Measure.map_apply hm measurableSet_Iio]
  congr 1
  congr 1
  ext y
  change -y < -x ↔ x < y
  constructor <;> intro h <;> linarith

end ProSto.Basics
