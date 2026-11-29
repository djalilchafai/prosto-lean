import ProSto.Conditioning.SourceConditionalGeneralHolderPositiveNorm
import ProSto.Conditioning.SourceConditionalGeneralHolderIntegralNorm
import ProSto.Conditioning.SourceConditionalEssentialSupremumDisintegration

/-! Internal identification with an actual disintegration. Every source
endpoint later constructs this kernel from primitive original variables.
For infinity, equality is derived from BOTH actual least-envelope properties,
not assumed as a conditional-essential-supremum contract. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceKernelEssentialSupremum_source_identification
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (hX : Measurable[mΩ] X) (f : E → ℝ≥0∞) (hf : Measurable f) :
    letI : MeasurableSpace Ω := mΩ
    letI : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down B
    ∀ K : Kernel (ULift.{0} Ω) E, IsMarkovKernel K →
      P.map (fun ω => (ULift.up ω,X ω))=(P.map (ULift.up : Ω → ULift.{0} Ω)) ⊗ₘ K →
      sourceConditionalEssentialSupremum (mΩ:=mΩ) P B hB (fun ω => f (X ω)) (hf.comp hX) =ᵐ[P]
        fun ω => sourceKernelEssentialSupremum K f (ULift.up ω) := by
  letI : MeasurableSpace Ω := mΩ
  letI : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down B
  intro K hK hJoint
  letI : IsMarkovKernel K := hK
  let N := sourceConditionalEssentialSupremum (mΩ:=mΩ) P B hB (fun ω => f (X ω)) (hf.comp hX)
  obtain ⟨hmN,hboundN,hminN⟩ := sourceConditionalEssentialSupremum_properties P B hB
    (fun ω => f (X ω)) (hf.comp hX)
  have hp := sourceKernelEssentialSupremum_original_properties P X (ULift.up : Ω → ULift.{0} Ω)
    hX (sourceSubtribuLift_measurable B hB) K hJoint f hf
  have hmK : Measurable[B] (fun ω => sourceKernelEssentialSupremum K f (ULift.up ω)) := by
    have h := hp.1
    change Measurable[MeasurableSpace.comap (ULift.up : Ω → ULift.{0} Ω)
      (MeasurableSpace.comap ULift.down B)] (fun ω => sourceKernelEssentialSupremum K f (ULift.up ω)) at h
    rw [sourceSubtribuLift_comap] at h
    exact h
  have hleft := hminN _ hmK hp.2.1
  have hd : @Measurable (ULift.{0} Ω) Ω (MeasurableSpace.comap ULift.down B) B ULift.down :=
    measurable_iff_comap_le.mpr le_rfl
  have hright := hp.2.2 (fun y => N y.down) (hmN.comp hd) hboundN
  filter_upwards [hleft,hright] with ω hl hr using le_antisymm hl hr

 theorem sourcePositiveConditionalLpNorm_kernel_identification
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (hX : Measurable[mΩ] X) (f : E → ℝ≥0∞) (hf : Measurable f) (p : ℝ≥0∞) :
    letI : MeasurableSpace Ω := mΩ
    letI : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down B
    ∀ K : Kernel (ULift.{0} Ω) E, IsMarkovKernel K →
      P.map (fun ω => (ULift.up ω,X ω))=(P.map (ULift.up : Ω → ULift.{0} Ω)) ⊗ₘ K →
      sourcePositiveConditionalLpNorm (mΩ:=mΩ) P B hB (fun ω => f (X ω)) (hf.comp hX) p =ᵐ[P]
        fun ω => sourcePositiveMeasureLpNorm (K (ULift.up ω)) f p := by
  letI : MeasurableSpace Ω := mΩ
  letI : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down B
  intro K hK hJoint
  letI : IsMarkovKernel K := hK
  by_cases hp : p=∞
  · have hh := sourceKernelEssentialSupremum_source_identification P B hB X hX f hf K hK hJoint
    filter_upwards [hh] with ω hh
    simpa [sourcePositiveConditionalLpNorm,sourcePositiveMeasureLpNorm,hp,sourceKernelEssentialSupremum] using hh
  · have he := conditionalKernel_original_condLExp P X (ULift.up : Ω → ULift.{0} Ω)
      hX (sourceSubtribuLift_measurable B hB) K hJoint (fun z => (f z)^p.toReal) (hf.pow_const p.toReal)
    rw [sourceSubtribuLift_comap] at he
    have hc := sourcePositiveCandidate_ae_eq_condLExp P B hB (fun ω => (f (X ω))^p.toReal)
      ((hf.comp hX).pow_const p.toReal)
    filter_upwards [hc,he] with ω hc he
    simp only [sourcePositiveConditionalLpNorm,if_neg hp,sourcePositiveMeasureLpNorm]
    rw [hc,he]

end ProSto.Conditioning
