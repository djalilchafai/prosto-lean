import ProSto.Conditioning.SourceConditionalEssentialSupremumProperties
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Actual conditional essential norm for AE measurable real inputs. The
measurable representative and its conditional kernel are constructed. The
real-valued version uses toReal; for L-infinity inputs it is finite AE. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def sourceEssentialNormInput {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (Y : Ω → ℝ) (hY : AEStronglyMeasurable[mΩ] Y P) : Ω → ℝ≥0∞ :=
  fun ω => ‖hY.mk Y ω‖ₑ

 theorem sourceEssentialNormInput_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (Y : Ω → ℝ) (hY : AEStronglyMeasurable[mΩ] Y P) :
    Measurable (sourceEssentialNormInput P Y hY) :=
  hY.stronglyMeasurable_mk.measurable.enorm

 theorem sourceEssentialNormInput_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (Y : Ω → ℝ) (hY : AEStronglyMeasurable[mΩ] Y P) :
    sourceEssentialNormInput P Y hY =ᵐ[P] fun ω => ‖Y ω‖ₑ :=
  hY.ae_eq_mk.symm.mono fun ω h => congrArg (fun x : ℝ => ‖x‖ₑ) h

def sourceConditionalEssentialNorm {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (Y : Ω → ℝ) (hY : AEStronglyMeasurable[mΩ] Y P) : Ω → ℝ≥0∞ :=
  sourceConditionalEssentialSupremum (mΩ := mΩ) P B hB (sourceEssentialNormInput P Y hY)
    (sourceEssentialNormInput_measurable P Y hY)

 theorem sourceConditionalEssentialNorm_properties {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (Y : Ω → ℝ) (hY : AEStronglyMeasurable[mΩ] Y P) :
    Measurable[B] (sourceConditionalEssentialNorm (mΩ := mΩ) P B hB Y hY) ∧
      (fun ω => ‖Y ω‖ₑ) ≤ᵐ[P] sourceConditionalEssentialNorm (mΩ := mΩ) P B hB Y hY ∧
      ∀ C : Ω → ℝ≥0∞, Measurable[B] C → (fun ω => ‖Y ω‖ₑ) ≤ᵐ[P] C →
        sourceConditionalEssentialNorm (mΩ := mΩ) P B hB Y hY ≤ᵐ[P] C := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨hm,hbound,hmin⟩ := sourceConditionalEssentialSupremum_properties P B hB
    (sourceEssentialNormInput P Y hY) (sourceEssentialNormInput_measurable P Y hY)
  have he := sourceEssentialNormInput_ae_eq P Y hY
  exact ⟨hm,he.symm.le.trans hbound,fun C hC hb => hmin C hC (he.le.trans hb)⟩

 theorem sourceConditionalEssentialNorm_congr_ae {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (Y Z : Ω → ℝ) (hY : AEStronglyMeasurable[mΩ] Y P) (hZ : AEStronglyMeasurable[mΩ] Z P)
    (he : Y =ᵐ[P] Z) :
    sourceConditionalEssentialNorm (mΩ := mΩ) P B hB Y hY =ᵐ[P]
      sourceConditionalEssentialNorm (mΩ := mΩ) P B hB Z hZ := by
  letI : MeasurableSpace Ω := mΩ
  have heN : (fun ω => ‖Y ω‖ₑ) =ᵐ[P] (fun ω => ‖Z ω‖ₑ) :=
    he.mono fun ω h => congrArg (fun x : ℝ => ‖x‖ₑ) h
  exact sourceConditionalEssentialSupremum_congr_ae P B hB
    (sourceEssentialNormInput P Y hY) (sourceEssentialNormInput P Z hZ)
    (sourceEssentialNormInput_measurable P Y hY) (sourceEssentialNormInput_measurable P Z hZ)
    ((sourceEssentialNormInput_ae_eq P Y hY).trans
      (heN.trans (sourceEssentialNormInput_ae_eq P Z hZ).symm))

 theorem sourceConditionalEssentialNorm_finite {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (Y : Ω → ℝ) (hY : MemLp Y ∞ P) :
    ∀ᵐ ω ∂P, sourceConditionalEssentialNorm (mΩ := mΩ) P B hB Y hY.aestronglyMeasurable ω < ∞ := by
  letI : MeasurableSpace Ω := mΩ
  have hb := (sourceConditionalEssentialNorm_properties P B hB Y hY.aestronglyMeasurable).2.2
    (fun _ => eLpNormEssSup Y P) measurable_const ae_le_eLpNormEssSup
  have ht : eLpNormEssSup Y P < ∞ := by simpa only [eLpNorm_exponent_top hY.aestronglyMeasurable] using hY.eLpNorm_lt_top
  exact hb.mono fun ω h => h.trans_lt ht

 theorem sourceConditionalEssentialNorm_toReal_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (Y : Ω → ℝ) (hY : AEStronglyMeasurable[mΩ] Y P) :
    Measurable[B] (fun ω => (sourceConditionalEssentialNorm (mΩ := mΩ) P B hB Y hY ω).toReal) := by
  letI : MeasurableSpace Ω := mΩ
  exact (sourceConditionalEssentialNorm_properties P B hB Y hY).1.ennreal_toReal

end ProSto.Conditioning
