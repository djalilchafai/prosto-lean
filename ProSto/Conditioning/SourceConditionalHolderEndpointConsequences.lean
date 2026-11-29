import ProSto.Conditioning.SourceConditionalHolderEndpoint

/-! Symmetric endpoint and exact conditional norm boundaries. These are
AE statements on the original space; toReal is never claimed to represent
an infinite conditional norm. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceConditionalEssentialNorm_projection
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (Y : Ω → ℝ)
    (hY : AEStronglyMeasurable[mΩ] Y P) (hm : Measurable[B] Y) :
    sourceConditionalEssentialNorm (mΩ := mΩ) P B hB Y hY =ᵐ[P] fun ω => ‖Y ω‖ₑ := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨hN,hbound,hmin⟩ := sourceConditionalEssentialNorm_properties P B hB Y hY
  have hme : Measurable[B] (fun ω => ‖Y ω‖ₑ) := by
    letI : MeasurableSpace Ω := B
    exact hm.enorm
  have hupper := hmin _ hme (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [hupper,hbound] with ω hu hl using le_antisymm hu hl

 theorem sourceConditionalEssentialNorm_const
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (c : ℝ) :
    sourceConditionalEssentialNorm (mΩ := mΩ) P B hB (fun _ => c) aestronglyMeasurable_const =ᵐ[P]
      fun _ => ‖c‖ₑ := by
  letI : MeasurableSpace Ω := mΩ
  exact sourceConditionalEssentialNorm_projection P B hB _ _ measurable_const

 theorem sourcePositiveCandidate_holder_top_one
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (U V : Ω → ℝ≥0∞)
    (hU : Measurable[mΩ] U) (hV : Measurable[mΩ] V) :
    sourcePositiveConditionalCandidate P B hB (fun ω => U ω*V ω) (hU.mul hV) ≤ᵐ[P]
      fun ω => sourceConditionalEssentialSupremum (mΩ := mΩ) P B hB U hU ω *
        sourcePositiveConditionalCandidate P B hB V hV ω := by
  letI : MeasurableSpace Ω := mΩ
  have hc := sourcePositiveCandidate_congr_ae P B hB
    (fun ω => U ω*V ω) (fun ω => V ω*U ω) (hU.mul hV) (hV.mul hU)
    (Eventually.of_forall fun ω => mul_comm _ _)
  filter_upwards [hc,sourcePositiveCandidate_holder_one_top P B hB V U hV hU]
    with ω hc hh
  rw [hc]
  exact hh.trans_eq (mul_comm _ _)

 theorem sourceSignedCandidate_holder_top_one
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (hX : MemLp X ∞ P) (hY : Integrable Y P) :
    sourceSignedConditionalCandidate P B hB (fun ω => |X ω*Y ω|)
      (hY.mul_of_top_right hX).abs ≤ᵐ[P]
      fun ω => (sourceConditionalEssentialNorm (mΩ := mΩ) P B hB X hX.aestronglyMeasurable ω).toReal *
        sourceSignedConditionalCandidate P B hB (fun ω => |Y ω|) hY.abs ω := by
  letI : MeasurableSpace Ω := mΩ
  have hc := sourceSignedCandidate_congr_ae P B hB
    (fun ω => |X ω*Y ω|) (fun ω => |Y ω*X ω|)
    (hY.mul_of_top_right hX).abs (hY.mul_of_top_left hX).abs
    (Eventually.of_forall fun ω => congrArg abs (mul_comm _ _))
  filter_upwards [hc,sourceSignedCandidate_holder_one_top P B hB Y X hY hX]
    with ω hc hh
  rw [hc]
  exact hh.trans_eq (mul_comm _ _)

 theorem sourceSignedCandidate_holder_top_one_abs
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (hX : MemLp X ∞ P) (hY : Integrable Y P) :
    (fun ω => |sourceSignedConditionalCandidate P B hB (fun ω => X ω*Y ω)
      (hY.mul_of_top_right hX) ω|) ≤ᵐ[P]
      fun ω => (sourceConditionalEssentialNorm (mΩ := mΩ) P B hB X hX.aestronglyMeasurable ω).toReal *
        sourceSignedConditionalCandidate P B hB (fun ω => |Y ω|) hY.abs ω := by
  letI : MeasurableSpace Ω := mΩ
  exact (sourceSignedCandidate_abs_le P B hB _ (hY.mul_of_top_right hX)).trans
    (sourceSignedCandidate_holder_top_one P B hB X Y hX hY)

end ProSto.Conditioning
