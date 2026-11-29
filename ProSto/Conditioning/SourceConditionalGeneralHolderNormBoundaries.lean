import ProSto.Conditioning.SourceConditionalGeneralHolderRealNorm

/-! Exact projection/constant boundaries for every source exponent in
[1,infinity], including zero/infinite positive constants and real AE versions.
These identify genuine local conditional norms, rather than global bounds. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourcePositiveConditionalLpNorm_projection
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (U : Ω → ℝ≥0∞)
    (hU : Measurable[mΩ] U) (hUB : Measurable[B] U) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    sourcePositiveConditionalLpNorm (mΩ:=mΩ) P B hB U hU p =ᵐ[P] U := by
  letI : MeasurableSpace Ω := mΩ
  by_cases hpt : p=∞
  · rw [hpt,sourcePositiveConditionalLpNorm_top]
    exact sourceConditionalEssentialSupremum_projection P B hB U hU hUB
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
    have hpow : Measurable[B] (fun ω => (U ω)^p.toReal) := by
      letI : MeasurableSpace Ω := B
      exact hUB.pow_const p.toReal
    have he := sourcePositiveCandidate_projection P B hB (fun ω => (U ω)^p.toReal)
      (hU.pow_const p.toReal) hpow
    filter_upwards [he] with ω he
    simp only [sourcePositiveConditionalLpNorm,if_neg hpt,he,one_div,ENNReal.rpow_rpow_inv hpr.ne']

 theorem sourcePositiveConditionalLpNorm_const
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (c : ℝ≥0∞) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    sourcePositiveConditionalLpNorm (mΩ:=mΩ) P B hB (fun _ => c) measurable_const p =ᵐ[P] fun _ => c := by
  letI : MeasurableSpace Ω := mΩ
  exact sourcePositiveConditionalLpNorm_projection P B hB _ measurable_const measurable_const p hp

 theorem sourceConditionalLpNorm_projection
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ)
    (hX : AEStronglyMeasurable[mΩ] X P) (hXB : Measurable[B] X) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    sourceConditionalLpNorm (mΩ:=mΩ) P B hB X hX p =ᵐ[P] fun ω => ‖X ω‖ₑ := by
  letI : MeasurableSpace Ω := mΩ
  have hmB : Measurable[B] (fun ω => ‖X ω‖ₑ) := by
    letI : MeasurableSpace Ω := B
    exact hXB.enorm
  have hm : Measurable[mΩ] (fun ω => ‖X ω‖ₑ) := hmB.mono hB le_rfl
  exact (sourcePositiveConditionalLpNorm_congr_ae P B hB _ _
    (sourceEssentialNormInput_measurable P X hX) hm p (sourceEssentialNormInput_ae_eq P X hX)).trans
    (sourcePositiveConditionalLpNorm_projection P B hB _ hm hmB p hp)

 theorem sourceConditionalLpNorm_const
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (c : ℝ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    sourceConditionalLpNorm (mΩ:=mΩ) P B hB (fun _ => c) aestronglyMeasurable_const p =ᵐ[P]
      fun _ => ‖c‖ₑ := by
  letI : MeasurableSpace Ω := mΩ
  exact sourceConditionalLpNorm_projection P B hB _ _ measurable_const p hp

end ProSto.Conditioning
