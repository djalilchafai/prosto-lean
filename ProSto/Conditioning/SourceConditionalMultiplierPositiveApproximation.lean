import ProSto.Conditioning.SourcePositiveConditionalBasicProperties
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Printed multiplier approximation529–532: measurable indicators, finite
simple sums, then monotone approximation of an arbitrary positive multiplier.
The approximation induction includes infinite values and zero-times-infinity. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourcePositiveCandidate_multiplier_approximation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X)
    (Z : Ω → ℝ≥0∞) (hZ : Measurable[B] Z) :
    (∫⁻ ω, X ω*Z ω ∂P) =
      ∫⁻ ω, sourcePositiveConditionalCandidate P B hB X hX ω*Z ω ∂P := by
  letI : MeasurableSpace Ω := mΩ
  let Y := sourcePositiveConditionalCandidate P B hB X hX
  have hY : Measurable[mΩ] Y := (sourcePositiveCandidate_measurable P B hB X hX).mono hB le_rfl
  refine @Measurable.ennreal_induction Ω B
    (fun Z => (∫⁻ ω, X ω*Z ω ∂P) = ∫⁻ ω, Y ω*Z ω ∂P) ?_ ?_ ?_ Z hZ
  · intro c A hA
    have hAI : MeasurableSet[mΩ] A := hB A hA
    simp_rw [← Set.indicator_mul_right]
    rw [lintegral_indicator hAI,lintegral_indicator hAI,
      lintegral_mul_const c hX,lintegral_mul_const c hY]
    exact congrArg (fun a : ℝ≥0∞ => a*c)
      (sourcePositiveCandidate_setLIntegral_eq P B hB X hX A hA).symm
  · intro f g hfg hf hg ihf ihg
    change (∫⁻ ω, X ω*(f ω+g ω) ∂P) = ∫⁻ ω, Y ω*(f ω+g ω) ∂P
    simp_rw [mul_add]
    rw [lintegral_add_left (f := fun ω => X ω*f ω) (hX.mul (hf.mono hB le_rfl)),
      lintegral_add_left (f := fun ω => Y ω*f ω) (hY.mul (hf.mono hB le_rfl)),ihf,ihg]
  · intro f hf hmono ih
    simp_rw [ENNReal.mul_iSup]
    rw [lintegral_iSup (f := fun n ω => X ω*f n ω) (fun n => hX.mul ((hf n).mono hB le_rfl))
      (fun n m h ω => mul_le_mul_right (hmono h ω) (X ω)),
      lintegral_iSup (f := fun n ω => Y ω*f n ω) (fun n => hY.mul ((hf n).mono hB le_rfl))
      (fun n m h ω => mul_le_mul_right (hmono h ω) (Y ω))]
    exact iSup_congr ih

end ProSto.Conditioning
