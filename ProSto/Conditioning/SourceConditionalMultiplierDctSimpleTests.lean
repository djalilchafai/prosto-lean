import ProSto.Conditioning.SourceConditionalMultiplierDctSimpleSequence
import ProSto.Conditioning.SourceSignedConditionalBasicProperties
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The printed indicator-to-simple step: the actual source event tests,
constant multiplication and finite addition, with every product L1 derived
from the finite range of the actual simple multiplier. -/
open MeasureTheory Filter Set
noncomputable section
namespace ProSto.Conditioning

 theorem sourceSignedCandidate_simple_multiplier_tests
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : Integrable X P)
    (F : @SimpleFunc Ω B ℝ) :
    (∫ ω, X ω*F ω ∂P) =
      ∫ ω, sourceSignedConditionalCandidate P B hB X hX ω*F ω ∂P := by
  letI : MeasurableSpace Ω := mΩ
  let Y := sourceSignedConditionalCandidate P B hB X hX
  have hY : Integrable Y P := (sourceSignedCandidate_properties P B hB X hX).2.1
  have ht := (sourceSignedCandidate_properties P B hB X hX).2.2
  refine @SimpleFunc.induction Ω ℝ B inferInstance
    (fun F => (∫ ω, X ω*F ω ∂P) = ∫ ω, Y ω*F ω ∂P) ?_ ?_ F
  · intro c A hA
    change (∫ ω, X ω*A.indicator (fun _ => c) ω ∂P) =
      ∫ ω, Y ω*A.indicator (fun _ => c) ω ∂P
    simp_rw [←Set.indicator_mul_right]
    rw [integral_indicator (hB A hA),integral_indicator (hB A hA),
      integral_mul_const,integral_mul_const]
    exact congrArg (fun r : ℝ => r*c) (ht A hA).symm
  · intro f g hfg ihf ihg
    change (∫ ω, X ω*(f ω+g ω) ∂P) = ∫ ω, Y ω*(f ω+g ω) ∂P
    simp_rw [mul_add]
    rw [integral_add (f := fun ω => X ω*f ω)
        (sourceSimpleMultiplier_product_integrable P B hB X hX f)
        (sourceSimpleMultiplier_product_integrable P B hB X hX g),
      integral_add (f := fun ω => Y ω*f ω)
        (sourceSimpleMultiplier_product_integrable P B hB Y hY f)
        (sourceSimpleMultiplier_product_integrable P B hB Y hY g),ihf,ihg]

end ProSto.Conditioning
