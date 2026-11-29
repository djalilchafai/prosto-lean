import ProSto.Conditioning.SourceConditionalEssentialSupremumDisintegration
import ProSto.Conditioning.ConditionalLawSourceTheorem

/-! An actual conditional essential supremum on an arbitrary original
subtribu. Its kernel is constructed from primitive original-space input,
and the object is the genuine fiber essential supremum, not a supplied
conditional envelope. No countable-generation/completeness premise on B. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

lemma sourceSubtribuLift_comap {Ω : Type*} (B : MeasurableSpace Ω) :
    MeasurableSpace.comap (ULift.up : Ω → ULift.{0} Ω)
      (MeasurableSpace.comap ULift.down B)=B := by
  rw [MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_id

lemma sourceSubtribuLift_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) :
    @Measurable Ω (ULift.{0} Ω) mΩ (MeasurableSpace.comap ULift.down B) ULift.up := by
  apply measurable_iff_comap_le.mpr
  rw [sourceSubtribuLift_comap]
  exact hB

def sourceConditionalEssentialKernel {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (Z : Ω → ℝ≥0∞) (hZ : Measurable[mΩ] Z) :
    @Kernel (ULift.{0} Ω) ℝ≥0∞ (MeasurableSpace.comap ULift.down B) inferInstance := by
  letI : MeasurableSpace Ω := mΩ
  letI : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down B
  exact Classical.choose (conditionalLaw_source_theorem P Z (ULift.up : Ω → ULift.{0} Ω) hZ
    (sourceSubtribuLift_measurable B hB))

theorem sourceConditionalEssentialKernel_properties {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (Z : Ω → ℝ≥0∞) (hZ : Measurable[mΩ] Z) :
    letI : MeasurableSpace Ω := mΩ
    letI : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down B
    IsMarkovKernel (sourceConditionalEssentialKernel (mΩ := mΩ) P B hB Z hZ) ∧
      P.map (fun ω => (ULift.up ω,Z ω)) =
        (P.map (ULift.up : Ω → ULift.{0} Ω)) ⊗ₘ sourceConditionalEssentialKernel (mΩ := mΩ) P B hB Z hZ := by
  letI : MeasurableSpace Ω := mΩ
  letI : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down B
  have h := Classical.choose_spec (conditionalLaw_source_theorem P Z (ULift.up : Ω → ULift.{0} Ω) hZ
    (sourceSubtribuLift_measurable B hB))
  exact ⟨h.1,h.2.1⟩

def sourceConditionalEssentialSupremum {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (Z : Ω → ℝ≥0∞) (hZ : Measurable[mΩ] Z) (ω : Ω) : ℝ≥0∞ :=
  @sourceKernelEssentialSupremum (ULift.{0} Ω) ℝ≥0∞
    (MeasurableSpace.comap ULift.down B) inferInstance
    (sourceConditionalEssentialKernel (mΩ := mΩ) P B hB Z hZ) id (ULift.up ω)

 theorem sourceConditionalEssentialSupremum_properties {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (Z : Ω → ℝ≥0∞) (hZ : Measurable[mΩ] Z) :
    Measurable[B] (sourceConditionalEssentialSupremum (mΩ := mΩ) P B hB Z hZ) ∧
      Z ≤ᵐ[P] sourceConditionalEssentialSupremum (mΩ := mΩ) P B hB Z hZ ∧
      ∀ C : Ω → ℝ≥0∞, Measurable[B] C → Z ≤ᵐ[P] C →
        sourceConditionalEssentialSupremum (mΩ := mΩ) P B hB Z hZ ≤ᵐ[P] C := by
  letI : MeasurableSpace Ω := mΩ
  letI : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down B
  let K := sourceConditionalEssentialKernel (mΩ := mΩ) P B hB Z hZ
  obtain ⟨hK,hJoint⟩ := sourceConditionalEssentialKernel_properties (mΩ := mΩ) P B hB Z hZ
  letI : IsMarkovKernel K := hK
  have hp := sourceKernelEssentialSupremum_original_properties P Z (ULift.up : Ω → ULift.{0} Ω)
    hZ (sourceSubtribuLift_measurable B hB) K hJoint id measurable_id
  have hm : Measurable[B] (sourceConditionalEssentialSupremum (mΩ := mΩ) P B hB Z hZ) := by
    change Measurable[B] (fun ω => sourceKernelEssentialSupremum K id (ULift.up ω))
    have hmp := hp.1
    change Measurable[MeasurableSpace.comap (ULift.up : Ω → ULift.{0} Ω)
      (MeasurableSpace.comap ULift.down B)] (fun ω => sourceKernelEssentialSupremum K id (ULift.up ω)) at hmp
    rw [sourceSubtribuLift_comap] at hmp
    exact hmp
  refine ⟨hm,hp.2.1,?_⟩
  intro C hC hbound
  have hDown : @Measurable (ULift.{0} Ω) Ω (MeasurableSpace.comap ULift.down B) B ULift.down :=
    measurable_iff_comap_le.mpr le_rfl
  exact hp.2.2 (fun y => C y.down) (hC.comp hDown) hbound

end ProSto.Conditioning
