import ProSto.Conditioning.SourceConditionalEssentialSupremumProperties
import ProSto.Conditioning.SourcePositiveConditionalBasicProperties

/-! Explicit general-r conditional Holder interpretation of the named
exercise513–514 in light of rappels134–140. For exponents in[1,infinity],
finite p is the actual conditional p-moment root; infinity is the actual
constructed least conditional essential envelope. Outside this exponent
domain no norm assertion is made. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def sourcePositiveConditionalLpNorm {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (U : Ω → ℝ≥0∞) (hU : Measurable[mΩ] U) (p : ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  if p=∞ then sourceConditionalEssentialSupremum (mΩ:=mΩ) P B hB U hU ω
  else (sourcePositiveConditionalCandidate P B hB (fun ω => (U ω)^p.toReal)
    (hU.pow_const p.toReal) ω)^(1/p.toReal)

 theorem sourcePositiveConditionalLpNorm_top {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (U : Ω → ℝ≥0∞) (hU : Measurable[mΩ] U) :
    sourcePositiveConditionalLpNorm (mΩ:=mΩ) P B hB U hU ∞ =
      sourceConditionalEssentialSupremum (mΩ:=mΩ) P B hB U hU := by
  funext ω; simp [sourcePositiveConditionalLpNorm]

 theorem sourcePositiveConditionalLpNorm_finite {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (U : Ω → ℝ≥0∞) (hU : Measurable[mΩ] U) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    sourcePositiveConditionalLpNorm (mΩ:=mΩ) P B hB U hU p =
      fun ω => (sourcePositiveConditionalCandidate P B hB (fun ω => (U ω)^p.toReal)
        (hU.pow_const p.toReal) ω)^(1/p.toReal) := by
  funext ω
  simp [sourcePositiveConditionalLpNorm,hp]

 theorem sourcePositiveConditionalLpNorm_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (U : Ω → ℝ≥0∞) (hU : Measurable[mΩ] U) (p : ℝ≥0∞) :
    Measurable[B] (sourcePositiveConditionalLpNorm (mΩ:=mΩ) P B hB U hU p) := by
  let : MeasurableSpace Ω := mΩ
  by_cases hp : p=∞
  · rw [hp,sourcePositiveConditionalLpNorm_top]
    exact (sourceConditionalEssentialSupremum_properties P B hB U hU).1
  · have hPow : Measurable[mΩ] (fun ω => (U ω)^p.toReal) := hU.pow_const p.toReal
    have hh : Measurable[B] (fun ω =>
        (sourcePositiveConditionalCandidate P B hB (fun ω => (U ω)^p.toReal) hPow ω)^(1/p.toReal)) := by
      let : MeasurableSpace Ω := B
      exact (sourcePositiveCandidate_measurable P B hB _ hPow).pow_const (1/p.toReal)
    rw [sourcePositiveConditionalLpNorm_finite P B hB U hU p hp]
    exact hh

 theorem sourcePositiveConditionalLpNorm_congr_ae {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (U V : Ω → ℝ≥0∞) (hU : Measurable[mΩ] U) (hV : Measurable[mΩ] V)
    (p : ℝ≥0∞) (he : U =ᵐ[P] V) :
    sourcePositiveConditionalLpNorm (mΩ:=mΩ) P B hB U hU p =ᵐ[P]
      sourcePositiveConditionalLpNorm (mΩ:=mΩ) P B hB V hV p := by
  let : MeasurableSpace Ω := mΩ
  by_cases hp : p=∞
  · simpa only [hp,sourcePositiveConditionalLpNorm_top] using
      sourceConditionalEssentialSupremum_congr_ae P B hB U V hU hV he
  · have hh := sourcePositiveCandidate_congr_ae P B hB _ _
      (hU.pow_const p.toReal) (hV.pow_const p.toReal)
      (he.mono fun ω h => congrArg (fun u : ℝ≥0∞ => u^p.toReal) h)
    filter_upwards [hh] with ω hh
    simp only [sourcePositiveConditionalLpNorm,ite_eq_right hp,hh]

end ProSto.Conditioning
