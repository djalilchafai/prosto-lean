import ProSto.Conditioning.SourceConditionalPropertyIdentification

/-! Generic extended-positive properties of the actual source truncation
construction (ch-conditionnement.tex423–443,524–527,533–535), including infinity. -/
open MeasureTheory Filter
open scoped ENNReal
namespace ProSto.Conditioning

theorem sourcePositiveCandidate_congr_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ≥0∞)
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y) (hXY : X =ᵐ[μ] Y) :
    sourcePositiveConditionalCandidate μ B hB X hX =ᵐ[μ]
      sourcePositiveConditionalCandidate μ B hB Y hY :=
  (sourcePositiveCandidate_ae_eq_condLExp μ B hB X hX).trans
    ((condLExp_congr_ae hXY).trans (sourcePositiveCandidate_ae_eq_condLExp μ B hB Y hY).symm)

theorem sourcePositiveCandidate_const
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (c : ℝ≥0∞) :
    sourcePositiveConditionalCandidate μ B hB (fun _ => c) measurable_const =ᵐ[μ]
      fun _ => c := by
  simpa only [condLExp_const hB μ c] using
    sourcePositiveCandidate_ae_eq_condLExp μ B hB (fun _ => c) measurable_const

theorem sourcePositiveCandidate_mono
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ≥0∞)
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y) (hXY : X ≤ᵐ[μ] Y) :
    sourcePositiveConditionalCandidate μ B hB X hX ≤ᵐ[μ]
      sourcePositiveConditionalCandidate μ B hB Y hY := by
  filter_upwards [sourcePositiveCandidate_ae_eq_condLExp μ B hB X hX,
    sourcePositiveCandidate_ae_eq_condLExp μ B hB Y hY,
    condLExp_mono (mΩ := B) hXY] with ω hx hy hm
  rwa [hx,hy]

theorem sourcePositiveCandidate_add
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ≥0∞)
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y) :
    sourcePositiveConditionalCandidate μ B hB (fun ω => X ω + Y ω) (hX.add hY) =ᵐ[μ]
      fun ω => sourcePositiveConditionalCandidate μ B hB X hX ω +
        sourcePositiveConditionalCandidate μ B hB Y hY ω := by
  filter_upwards [sourcePositiveCandidate_ae_eq_condLExp μ B hB (fun ω => X ω + Y ω) (hX.add hY),
    sourcePositiveCandidate_ae_eq_condLExp μ B hB X hX,
    sourcePositiveCandidate_ae_eq_condLExp μ B hB Y hY,
    condLExp_add_left (mΩ := B) Y hX.aemeasurable] with ω hs hx hy ha
  exact hs.trans (ha.trans (congrArg₂ (fun x y : ℝ≥0∞ => x+y) hx.symm hy.symm))

theorem sourcePositiveCandidate_smul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞)
    (hX : Measurable[mΩ] X) (c : ℝ≥0∞) :
    sourcePositiveConditionalCandidate μ B hB (fun ω => c * X ω) (measurable_const.mul hX) =ᵐ[μ]
      fun ω => c * sourcePositiveConditionalCandidate μ B hB X hX ω := by
  have hs := sourcePositiveCandidate_ae_eq_condLExp μ B hB (fun ω => c * X ω) (measurable_const.mul hX)
  have hc := condLExp_smul (P := μ) (mΩ := B) X hX.aemeasurable c
  filter_upwards [hs,sourcePositiveCandidate_ae_eq_condLExp μ B hB X hX,hc] with ω hs hx hc
  exact hs.trans (hc.trans (congrArg (fun x : ℝ≥0∞ => c*x) hx.symm))

theorem sourcePositiveCandidate_linear_combination
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ≥0∞)
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y) (a b : ℝ≥0∞) :
    sourcePositiveConditionalCandidate μ B hB (fun ω => a * X ω + b * Y ω)
      ((measurable_const.mul hX).add (measurable_const.mul hY)) =ᵐ[μ]
      fun ω => a * sourcePositiveConditionalCandidate μ B hB X hX ω +
        b * sourcePositiveConditionalCandidate μ B hB Y hY ω := by
  filter_upwards [sourcePositiveCandidate_add μ B hB (fun ω => a * X ω) (fun ω => b * Y ω)
    (measurable_const.mul hX) (measurable_const.mul hY),sourcePositiveCandidate_smul μ B hB X hX a,
    sourcePositiveCandidate_smul μ B hB Y hY b] with ω ha hx hy
  exact ha.trans (congrArg₂ (fun x y : ℝ≥0∞ => x+y) hx hy)

theorem sourcePositiveCandidate_lintegral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) :
    ∫⁻ ω, sourcePositiveConditionalCandidate μ B hB X hX ω ∂μ = ∫⁻ ω, X ω ∂μ := by
  simpa using sourcePositiveCandidate_setLIntegral_eq μ B hB X hX Set.univ MeasurableSet.univ

theorem sourcePositiveCandidate_projection
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞)
    (hX : Measurable[mΩ] X) (hm : Measurable[B] X) :
    sourcePositiveConditionalCandidate μ B hB X hX =ᵐ[μ] X := by
  simpa only [condLExp_eq_self hB μ hm] using
    sourcePositiveCandidate_ae_eq_condLExp μ B hB X hX

end ProSto.Conditioning
