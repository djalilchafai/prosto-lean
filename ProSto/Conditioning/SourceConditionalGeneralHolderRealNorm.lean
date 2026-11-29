import ProSto.Conditioning.SourceConditionalGeneralHolderPositiveNorm
import ProSto.Conditioning.SourceConditionalEssentialNorm

/-! Actual extended-valued conditional Lp norm for original real AE inputs.
At infinity this is exactly the accepted constructed conditional essential
norm, not a global bound or a caller envelope. Finite exponents use the
actual source conditional moments of a derived measurable norm version. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def sourceConditionalLpNorm {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → ℝ) (hX : AEStronglyMeasurable[mΩ] X P) (p : ℝ≥0∞) : Ω → ℝ≥0∞ :=
  sourcePositiveConditionalLpNorm (mΩ:=mΩ) P B hB (sourceEssentialNormInput P X hX)
    (sourceEssentialNormInput_measurable P X hX) p

 theorem sourceConditionalLpNorm_top {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → ℝ) (hX : AEStronglyMeasurable[mΩ] X P) :
    sourceConditionalLpNorm (mΩ:=mΩ) P B hB X hX ∞ =
      sourceConditionalEssentialNorm (mΩ:=mΩ) P B hB X hX := by
  letI : MeasurableSpace Ω := mΩ
  unfold sourceConditionalLpNorm
  rw [sourcePositiveConditionalLpNorm_top]
  rfl

 theorem sourceConditionalLpNorm_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → ℝ) (hX : AEStronglyMeasurable[mΩ] X P) (p : ℝ≥0∞) :
    Measurable[B] (sourceConditionalLpNorm (mΩ:=mΩ) P B hB X hX p) := by
  letI : MeasurableSpace Ω := mΩ
  exact sourcePositiveConditionalLpNorm_measurable P B hB _ (sourceEssentialNormInput_measurable P X hX) p

 theorem sourceConditionalLpNorm_congr_ae {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X Y : Ω → ℝ) (hX : AEStronglyMeasurable[mΩ] X P) (hY : AEStronglyMeasurable[mΩ] Y P)
    (p : ℝ≥0∞) (he : X =ᵐ[P] Y) :
    sourceConditionalLpNorm (mΩ:=mΩ) P B hB X hX p =ᵐ[P]
      sourceConditionalLpNorm (mΩ:=mΩ) P B hB Y hY p := by
  letI : MeasurableSpace Ω := mΩ
  have heN : (fun ω => ‖X ω‖ₑ) =ᵐ[P] (fun ω => ‖Y ω‖ₑ) :=
    he.mono fun ω h => congrArg (fun x : ℝ => ‖x‖ₑ) h
  have hnorm : sourceEssentialNormInput P X hX =ᵐ[P] sourceEssentialNormInput P Y hY :=
    (sourceEssentialNormInput_ae_eq P X hX).trans
      (heN.trans (sourceEssentialNormInput_ae_eq P Y hY).symm)
  exact sourcePositiveConditionalLpNorm_congr_ae P B hB _ _
    (sourceEssentialNormInput_measurable P X hX) (sourceEssentialNormInput_measurable P Y hY) p hnorm

end ProSto.Conditioning
