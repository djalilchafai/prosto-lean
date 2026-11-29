import ProSto.Conditioning.SourceConditionalGeneralHolderPositiveNorm

/-! Power and product laws for the ACTUAL conditional essential envelope.
These are derived from its constructed minimality, including zero/infinity;
no desired conditional bound or essential-supremum law is supplied. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceConditionalEssentialSupremum_rpow
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (U : Ω → ℝ≥0∞) (hU : Measurable[mΩ] U)
    (a : ℝ) (ha : 0 < a) :
    sourceConditionalEssentialSupremum (mΩ:=mΩ) P B hB (fun ω => (U ω)^a) (hU.pow_const a) =ᵐ[P]
      fun ω => (sourceConditionalEssentialSupremum (mΩ:=mΩ) P B hB U hU ω)^a := by
  letI : MeasurableSpace Ω := mΩ
  let N := sourceConditionalEssentialSupremum (mΩ:=mΩ) P B hB U hU
  let M := sourceConditionalEssentialSupremum (mΩ:=mΩ) P B hB (fun ω => (U ω)^a) (hU.pow_const a)
  obtain ⟨hN,hUN,hminN⟩ := sourceConditionalEssentialSupremum_properties P B hB U hU
  obtain ⟨hM,hUM,hminM⟩ := sourceConditionalEssentialSupremum_properties P B hB
    (fun ω => (U ω)^a) (hU.pow_const a)
  have hNp : Measurable[B] (fun ω => (N ω)^a) := by
    letI : MeasurableSpace Ω := B
    exact hN.pow_const a
  have hMi : Measurable[B] (fun ω => (M ω)^(1/a)) := by
    letI : MeasurableSpace Ω := B
    exact hM.pow_const (1/a)
  have hup : M ≤ᵐ[P] fun ω => (N ω)^a := hminM _ hNp
    (hUN.mono fun ω h => ENNReal.rpow_le_rpow h ha.le)
  have hInv : U ≤ᵐ[P] fun ω => (M ω)^(1/a) := by
    filter_upwards [hUM] with ω h
    have hi := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1/a)
    simpa only [one_div,ENNReal.rpow_rpow_inv ha.ne'] using hi
  have hlo := hminN _ hMi hInv
  filter_upwards [hup,hlo] with ω hup hlo
  apply le_antisymm hup
  have hh := ENNReal.rpow_le_rpow hlo ha.le
  simpa only [one_div,ENNReal.rpow_inv_rpow ha.ne'] using hh

 theorem sourceConditionalEssentialSupremum_mul_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (U V : Ω → ℝ≥0∞)
    (hU : Measurable[mΩ] U) (hV : Measurable[mΩ] V) :
    sourceConditionalEssentialSupremum (mΩ:=mΩ) P B hB (fun ω => U ω*V ω) (hU.mul hV) ≤ᵐ[P]
      fun ω => sourceConditionalEssentialSupremum (mΩ:=mΩ) P B hB U hU ω *
        sourceConditionalEssentialSupremum (mΩ:=mΩ) P B hB V hV ω := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨hN,hUN,hminN⟩ := sourceConditionalEssentialSupremum_properties P B hB U hU
  obtain ⟨hM,hVM,hminM⟩ := sourceConditionalEssentialSupremum_properties P B hB V hV
  have hm : Measurable[B] (fun ω => sourceConditionalEssentialSupremum (mΩ:=mΩ) P B hB U hU ω *
      sourceConditionalEssentialSupremum (mΩ:=mΩ) P B hB V hV ω) := by
    letI : MeasurableSpace Ω := B
    exact hN.mul hM
  apply (sourceConditionalEssentialSupremum_properties P B hB _ (hU.mul hV)).2.2 _ hm
  filter_upwards [hUN,hVM] with ω hu hv
  change U ω*V ω ≤ _
  exact mul_le_mul hu hv bot_le bot_le

end ProSto.Conditioning
