import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Group.MinMax

/-! Integrability of the signed-parts products is derived from the actual
product's L1 assumption; neither multiplier nor its parts need be L1. -/
open MeasureTheory Filter
noncomputable section
namespace ProSto.Conditioning

 theorem sourceMultiplier_posPart_product_integrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (X Z : Ω → ℝ)
    (hX : Measurable X) (hZ : Measurable Z) (hXZ : Integrable (fun ω => X ω*Z ω) P) :
    Integrable (fun ω => max (X ω) 0*Z ω) P := by
  apply hXZ.abs.mono' ((hX.max measurable_const).mul hZ).aestronglyMeasurable
  filter_upwards with ω
  change |max (X ω) 0*Z ω| ≤ |X ω*Z ω|
  by_cases h : 0 ≤ X ω
  · simp only [max_eq_left h,Real.norm_eq_abs,le_refl]
  · simp only [max_eq_right (le_of_not_ge h),zero_mul,abs_zero,abs_nonneg]

 theorem sourceMultiplier_negPart_product_integrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (X Z : Ω → ℝ)
    (hX : Measurable X) (hZ : Measurable Z) (hXZ : Integrable (fun ω => X ω*Z ω) P) :
    Integrable (fun ω => max (-X ω) 0*Z ω) P := by
  apply sourceMultiplier_posPart_product_integrable P (fun ω => -X ω) Z hX.neg hZ
  have hi := hXZ.neg
  change Integrable (fun ω => -(X ω*Z ω)) P at hi
  simpa only [neg_mul] using hi

 theorem sourceMultiplier_product_posPart_integrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (X Z : Ω → ℝ)
    (hX : Measurable X) (hZ : Measurable Z) (hXZ : Integrable (fun ω => X ω*Z ω) P) :
    Integrable (fun ω => X ω*max (Z ω) 0) P := by
  have hi : Integrable (fun ω => Z ω*X ω) P := by simpa only [mul_comm] using hXZ
  have h := sourceMultiplier_posPart_product_integrable P Z X hZ hX hi
  simpa only [mul_comm] using h

 theorem sourceMultiplier_product_negPart_integrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (X Z : Ω → ℝ)
    (hX : Measurable X) (hZ : Measurable Z) (hXZ : Integrable (fun ω => X ω*Z ω) P) :
    Integrable (fun ω => X ω*max (-Z ω) 0) P := by
  have hi : Integrable (fun ω => Z ω*X ω) P := by simpa only [mul_comm] using hXZ
  have h := sourceMultiplier_negPart_product_integrable P Z X hZ hX hi
  simpa only [mul_comm] using h

end ProSto.Conditioning
