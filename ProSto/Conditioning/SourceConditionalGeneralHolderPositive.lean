import ProSto.Conditioning.SourceConditionalGeneralHolderMeasureInequality
import ProSto.Conditioning.SourceConditionalGeneralHolderKernelIdentification
import ProSto.Conditioning.ConditionalLawSourceTheorem

/-! Explicit general-r conditional Holder extension of the named exercise,
with actual original-space conditional moment / essential-supremum norms.
The auxiliary joint law is constructed from primitive observations; no
kernel, envelope, moment or desired conditional inequality is supplied. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourcePositiveConditionalLpNorm_holder
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (U V : Ω → ℝ≥0∞)
    (hU : Measurable[mΩ] U) (hV : Measurable[mΩ] V)
    (p q r : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (heq : 1/r=1/p+1/q) :
    sourcePositiveConditionalLpNorm (mΩ:=mΩ) P B hB (fun ω => U ω*V ω) (hU.mul hV) r ≤ᵐ[P]
      fun ω => sourcePositiveConditionalLpNorm (mΩ:=mΩ) P B hB U hU p ω *
        sourcePositiveConditionalLpNorm (mΩ:=mΩ) P B hB V hV q ω := by
  letI : MeasurableSpace Ω := mΩ
  letI : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down B
  let W := fun ω => (U ω,V ω)
  have hW : Measurable W := hU.prodMk hV
  obtain ⟨K,hK,hJoint,_⟩ := conditionalLaw_source_theorem P W
    (ULift.up : Ω → ULift.{0} Ω) hW (sourceSubtribuLift_measurable B hB)
  letI : IsMarkovKernel K := hK
  have hx := sourcePositiveConditionalLpNorm_kernel_identification P B hB W hW
    (Prod.fst : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) measurable_fst p K hK hJoint
  have hy := sourcePositiveConditionalLpNorm_kernel_identification P B hB W hW
    (Prod.snd : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) measurable_snd q K hK hJoint
  have ht := sourcePositiveConditionalLpNorm_kernel_identification P B hB W hW
    (fun z : ℝ≥0∞ × ℝ≥0∞ => z.1*z.2) (measurable_fst.mul measurable_snd) r K hK hJoint
  filter_upwards [hx,hy,ht] with ω hx hy ht
  change sourcePositiveConditionalLpNorm P B hB U hU p ω = _ at hx
  change sourcePositiveConditionalLpNorm P B hB V hV q ω = _ at hy
  change sourcePositiveConditionalLpNorm P B hB (fun ω => U ω*V ω) (hU.mul hV) r ω = _ at ht
  rw [hx,hy,ht]
  exact sourcePositiveMeasureLpNorm_holder (K (ULift.up ω)) Prod.fst Prod.snd
    measurable_fst measurable_snd p q r hp hq hr heq

end ProSto.Conditioning
