import ProSto.Conditioning.SourceConditionalMultiplierWeakSigned

/-! AE-B-measurable signed multiplier versions, on the SAME original
probability space. All replacements and product integrability are derived;
neither completeness nor an ambient-to-subtribu AE upgrade is invoked. -/
open MeasureTheory Filter
noncomputable section
namespace ProSto.Conditioning

 theorem sourceSignedCandidate_multiplier_pullout_ae
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ)
    (hZ : AEStronglyMeasurable[B] Z P) (hX : Integrable X P)
    (hXZ : Integrable (fun ω => X ω*Z ω) P) :
    sourceSignedConditionalCandidate P B hB (fun ω => X ω*Z ω) hXZ =ᵐ[P]
      fun ω => Z ω*sourceSignedConditionalCandidate P B hB X hX ω := by
  letI : MeasurableSpace Ω := mΩ
  let W := hZ.mk Z
  have hmW : Measurable[B] W := hZ.stronglyMeasurable_mk.measurable
  have he : Z =ᵐ[P] W := hZ.ae_eq_mk
  have heX : (fun ω => X ω*Z ω) =ᵐ[P] fun ω => X ω*W ω :=
    he.mono fun ω h => congrArg (fun z : ℝ => X ω*z) h
  have hXW : Integrable (fun ω => X ω*W ω) P := hXZ.congr heX
  have heCE := sourceSignedCandidate_congr_ae P B hB _ _ hXZ hXW heX
  filter_upwards [he,heCE,sourceSignedCandidate_multiplier_pullout P B hB X W hmW hX hXW]
    with ω hz hce hh
  rw [hce,hh,hz]

 theorem sourceSignedCandidate_multiplier_product_integrable_ae
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ)
    (hZ : AEStronglyMeasurable[B] Z P) (hX : Integrable X P)
    (hXZ : Integrable (fun ω => X ω*Z ω) P) :
    Integrable (fun ω => Z ω*sourceSignedConditionalCandidate P B hB X hX ω) P := by
  letI : MeasurableSpace Ω := mΩ
  exact (sourceSignedCandidate_properties P B hB _ hXZ).2.1.congr
    (sourceSignedCandidate_multiplier_pullout_ae P B hB X Z hZ hX hXZ)

end ProSto.Conditioning
