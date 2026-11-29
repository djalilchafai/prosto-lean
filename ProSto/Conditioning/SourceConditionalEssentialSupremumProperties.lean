import ProSto.Conditioning.SourceConditionalEssentialSupremumConstruction

/-! Minimality, versions and boundary properties of the constructed conditional
essential supremum. All statements concern the actual original measure. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (B : MeasurableSpace Ω) (hB : B ≤ mΩ)

 theorem sourceConditionalEssentialSupremum_congr_ae
    (Z Z' : Ω → ℝ≥0∞) (hZ : Measurable[mΩ] Z) (hZ' : Measurable[mΩ] Z')
    (he : Z =ᵐ[P] Z') :
    sourceConditionalEssentialSupremum (mΩ := mΩ) P B hB Z hZ =ᵐ[P]
      sourceConditionalEssentialSupremum (mΩ := mΩ) P B hB Z' hZ' := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨hm,hbound,hmin⟩ := sourceConditionalEssentialSupremum_properties P B hB Z hZ
  obtain ⟨hm',hbound',hmin'⟩ := sourceConditionalEssentialSupremum_properties P B hB Z' hZ'
  have hle := hmin _ hm' (he.le.trans hbound')
  have hge := hmin' _ hm (he.symm.le.trans hbound)
  filter_upwards [hle,hge] with ω hle hge using le_antisymm hle hge

 theorem sourceConditionalEssentialSupremum_projection
    (Z : Ω → ℝ≥0∞) (hZ : Measurable[mΩ] Z) (hZB : Measurable[B] Z) :
    sourceConditionalEssentialSupremum (mΩ := mΩ) P B hB Z hZ =ᵐ[P] Z := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨hm,hbound,hmin⟩ := sourceConditionalEssentialSupremum_properties P B hB Z hZ
  filter_upwards [hmin Z hZB (Eventually.of_forall fun _ => le_rfl),hbound]
    with ω hle hge using le_antisymm hle hge

 theorem sourceConditionalEssentialSupremum_global_bound
    (Z : Ω → ℝ≥0∞) (hZ : Measurable[mΩ] Z) :
    sourceConditionalEssentialSupremum (mΩ := mΩ) P B hB Z hZ ≤ᵐ[P]
      fun _ => essSup Z P := by
  letI : MeasurableSpace Ω := mΩ
  exact (sourceConditionalEssentialSupremum_properties P B hB Z hZ).2.2
    _ measurable_const (ae_le_essSup (f := Z) (μ := P))

 theorem sourceConditionalEssentialSupremum_const (c : ℝ≥0∞) :
    sourceConditionalEssentialSupremum (mΩ := mΩ) P B hB (fun _ => c) measurable_const =ᵐ[P]
      fun _ => c := by
  letI : MeasurableSpace Ω := mΩ
  exact sourceConditionalEssentialSupremum_projection P B hB _ measurable_const measurable_const

 theorem sourceConditionalEssentialSupremum_representation
    (Z : Ω → ℝ≥0∞) (hZ : Measurable[mΩ] Z) (ω : Ω) :
    sourceConditionalEssentialSupremum (mΩ := mΩ) P B hB Z hZ ω =
      sInf {a : ℝ≥0∞ | sourceConditionalEssentialKernel (mΩ := mΩ) P B hB Z hZ
        (ULift.up ω) {z | a < z} = 0} := by
  letI : MeasurableSpace Ω := mΩ
  letI : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down B
  exact sourceKernelEssentialSupremum_representation _ id _
end ProSto.Conditioning
