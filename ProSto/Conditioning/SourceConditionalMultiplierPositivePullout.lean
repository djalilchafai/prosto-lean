import ProSto.Conditioning.SourceConditionalMultiplierPositiveApproximation

/-! Positive extraction556–564, obtained from the printed indicator/simple/
monotone multiplier approximation and the source event uniqueness theorem.
All quantities are extended nonnegative, including infinities. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourcePositiveCandidate_multiplier_pullout
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X)
    (Z : Ω → ℝ≥0∞) (hZ : Measurable[B] Z) :
    sourcePositiveConditionalCandidate P B hB (fun ω => X ω*Z ω)
      (hX.mul (hZ.mono hB le_rfl)) =ᵐ[P]
      fun ω => Z ω*sourcePositiveConditionalCandidate P B hB X hX ω := by
  letI : MeasurableSpace Ω := mΩ
  let Y := sourcePositiveConditionalCandidate P B hB X hX
  have hYB : Measurable[B] Y := sourcePositiveCandidate_measurable P B hB X hX
  have hZY : Measurable[B] (fun ω => Z ω*Y ω) := by
    letI : MeasurableSpace Ω := B
    exact hZ.mul hYB
  apply sourcePositiveConditional_unique P B hB (fun ω => X ω*Z ω)
    _ _ (sourcePositiveCandidate_measurable P B hB _ _) hZY
    (sourcePositiveCandidate_setLIntegral_eq P B hB _ _)
  intro A hA
  have hw := sourcePositiveCandidate_multiplier_approximation P B hB X hX
    (A.indicator Z) (by letI : MeasurableSpace Ω := B; exact hZ.indicator hA)
  simp_rw [← Set.indicator_mul_right] at hw
  rw [lintegral_indicator (hB A hA),lintegral_indicator (hB A hA)] at hw
  calc
    (∫⁻ ω in A, Z ω*Y ω ∂P) = ∫⁻ ω in A, Y ω*Z ω ∂P := by
      apply lintegral_congr; intro ω; exact mul_comm _ _
    _ = _ := hw.symm

end ProSto.Conditioning
