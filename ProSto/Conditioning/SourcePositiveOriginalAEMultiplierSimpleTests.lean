import ProSto.Conditioning.SourcePositiveOriginalAEMultiplierSimple

/-! The finite-simple step of the positive multiplier proof: indicator
tests and finite additivity, before the actual MCT limits. This does not
assume the desired multiplier identity for an arbitrary B-AE input. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourcePositiveOriginalAEMultiplier_raw_simple_tests {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞)
    (hX : Measurable[mΩ] X) (F : @SimpleFunc Ω B ℝ≥0∞) :
    (∫⁻ ω, X ω*F ω ∂P) =
      ∫⁻ ω, sourcePositiveConditionalCandidate P B hB X hX ω*F ω ∂P := by
  classical
  letI : MeasurableSpace Ω := mΩ
  let Y := sourcePositiveConditionalCandidate P B hB X hX
  have hY : Measurable[mΩ] Y := (sourcePositiveCandidate_measurable P B hB X hX).mono hB le_rfl
  refine @SimpleFunc.induction Ω ℝ≥0∞ B inferInstance
    (fun G => (∫⁻ ω, X ω*G ω ∂P) = ∫⁻ ω, Y ω*G ω ∂P) ?_ ?_ F
  · intro c A hA
    change (∫⁻ ω, X ω*(A.indicator (fun _ => c)) ω ∂P) =
      ∫⁻ ω, Y ω*(A.indicator (fun _ => c)) ω ∂P
    simp_rw [← Set.indicator_mul_right]
    rw [lintegral_indicator (hB A hA),lintegral_indicator (hB A hA),
      lintegral_mul_const c hX,lintegral_mul_const c hY]
    exact congrArg (fun a : ℝ≥0∞ => a*c)
      (sourcePositiveCandidate_setLIntegral_eq P B hB X hX A hA).symm
  · intro f g hfg hf hg
    change (∫⁻ ω, X ω*(f ω+g ω) ∂P) = ∫⁻ ω, Y ω*(f ω+g ω) ∂P
    simp_rw [mul_add]
    have hfm : Measurable[mΩ] (fun ω => f ω) := by
      have hfb : Measurable[B] (fun ω => f ω) := by
        letI : MeasurableSpace Ω := B
        exact f.measurable
      exact hfb.mono hB le_rfl
    rw [lintegral_add_left (f := fun ω => X ω*f ω) (hX.mul hfm),
      lintegral_add_left (f := fun ω => Y ω*f ω) (hY.mul hfm),hf,hg]

theorem sourcePositiveOriginalAEMultiplier_simple_tests {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞)
    (hX : AEMeasurable[mΩ] X P) (F : @SimpleFunc Ω B ℝ≥0∞) :
    (∫⁻ ω, X ω*F ω ∂P) =
      ∫⁻ ω, sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB X hX ω*F ω ∂P := by
  calc
    _ = ∫⁻ ω, hX.mk X ω*F ω ∂P :=
      lintegral_congr_ae (hX.ae_eq_mk.mono (fun ω hω => congrArg (fun x : ℝ≥0∞ => x*F ω) hω))
    _ = _ := sourcePositiveOriginalAEMultiplier_raw_simple_tests (mΩ:=mΩ) P B hB
      _ hX.measurable_mk F

end ProSto.Conditioning
