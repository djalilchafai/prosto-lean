import ProSto.Conditioning.SourceConditionalPropertyIdentification

/-! Generic L1 properties of the actual source signed-parts construction,
ch-conditionnement.tex423–443 and projection524–527 / expectation533–535. No L2 or
bounded-input restriction is imposed. Equalities are explicitly AE. -/
open MeasureTheory Filter
open scoped ENNReal
namespace ProSto.Conditioning

theorem sourceSignedCandidate_congr_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hXY : X =ᵐ[μ] Y) :
    sourceSignedConditionalCandidate μ B hB X hX =ᵐ[μ]
      sourceSignedConditionalCandidate μ B hB Y hY :=
  (sourceSignedCandidate_ae_eq_condExp μ B hB X hX).trans
    ((condExp_congr_ae hXY).trans (sourceSignedCandidate_ae_eq_condExp μ B hB Y hY).symm)

theorem sourceSignedCandidate_const
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (c : ℝ) :
    sourceSignedConditionalCandidate μ B hB (fun _ => c) (integrable_const c) =ᵐ[μ]
      fun _ => c := by
  simpa only [condExp_const hB] using
    sourceSignedCandidate_ae_eq_condExp μ B hB (fun _ => c) (integrable_const c)

theorem sourceSignedCandidate_nonneg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ)
    (hX : Integrable X μ) (hPos : 0 ≤ᵐ[μ] X) :
    0 ≤ᵐ[μ] sourceSignedConditionalCandidate μ B hB X hX := by
  filter_upwards [sourceSignedCandidate_ae_eq_condExp μ B hB X hX,
    condExp_nonneg (m := B) hPos] with ω he hp
  rwa [he]

theorem sourceSignedCandidate_mono
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hXY : X ≤ᵐ[μ] Y) :
    sourceSignedConditionalCandidate μ B hB X hX ≤ᵐ[μ]
      sourceSignedConditionalCandidate μ B hB Y hY := by
  filter_upwards [sourceSignedCandidate_ae_eq_condExp μ B hB X hX,
    sourceSignedCandidate_ae_eq_condExp μ B hB Y hY,
    condExp_mono (m := B) hX hY hXY] with ω hx hy hm
  rwa [hx,hy]

theorem sourceSignedCandidate_add
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (hX : Integrable X μ) (hY : Integrable Y μ) :
    sourceSignedConditionalCandidate μ B hB (fun ω => X ω + Y ω) (hX.add hY) =ᵐ[μ]
      fun ω => sourceSignedConditionalCandidate μ B hB X hX ω +
        sourceSignedConditionalCandidate μ B hB Y hY ω := by
  filter_upwards [sourceSignedCandidate_ae_eq_condExp μ B hB (fun ω => X ω + Y ω) (hX.add hY),
    sourceSignedCandidate_ae_eq_condExp μ B hB X hX,
    sourceSignedCandidate_ae_eq_condExp μ B hB Y hY, condExp_add hX hY B] with ω hs hx hy ha
  exact hs.trans (ha.trans (congrArg₂ (fun x y : ℝ => x+y) hx.symm hy.symm))

theorem sourceSignedCandidate_smul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ)
    (hX : Integrable X μ) (c : ℝ) :
    sourceSignedConditionalCandidate μ B hB (fun ω => c * X ω) (hX.const_mul c) =ᵐ[μ]
      fun ω => c * sourceSignedConditionalCandidate μ B hB X hX ω := by
  have hs := sourceSignedCandidate_ae_eq_condExp μ B hB (fun ω => c * X ω) (hX.const_mul c)
  have hc := condExp_smul c X B (μ := μ)
  filter_upwards [hs,sourceSignedCandidate_ae_eq_condExp μ B hB X hX,hc] with ω hs hx hc
  exact hs.trans (hc.trans (congrArg (fun x : ℝ => c*x) hx.symm))

theorem sourceSignedCandidate_linear_combination
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (hX : Integrable X μ) (hY : Integrable Y μ) (a b : ℝ) :
    sourceSignedConditionalCandidate μ B hB (fun ω => a * X ω + b * Y ω)
      ((hX.const_mul a).add (hY.const_mul b)) =ᵐ[μ]
      fun ω => a * sourceSignedConditionalCandidate μ B hB X hX ω +
        b * sourceSignedConditionalCandidate μ B hB Y hY ω := by
  filter_upwards [sourceSignedCandidate_add μ B hB (fun ω => a * X ω) (fun ω => b * Y ω)
    (hX.const_mul a) (hY.const_mul b),sourceSignedCandidate_smul μ B hB X hX a,
    sourceSignedCandidate_smul μ B hB Y hY b] with ω ha hx hy
  exact ha.trans (congrArg₂ (fun x y : ℝ => x+y) hx hy)

theorem sourceSignedCandidate_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : Integrable X μ) :
    ∫ ω, sourceSignedConditionalCandidate μ B hB X hX ω ∂μ = ∫ ω, X ω ∂μ := by
  simpa using (sourceSignedCandidate_properties μ B hB X hX).2.2 Set.univ MeasurableSet.univ

theorem sourceSignedCandidate_projection
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ)
    (hX : Integrable X μ) (hm : Measurable[B] X) :
    sourceSignedConditionalCandidate μ B hB X hX =ᵐ[μ] X := by
  simpa only [condExp_of_stronglyMeasurable hB hm.stronglyMeasurable hX] using
    sourceSignedCandidate_ae_eq_condExp μ B hB X hX

end ProSto.Conditioning
