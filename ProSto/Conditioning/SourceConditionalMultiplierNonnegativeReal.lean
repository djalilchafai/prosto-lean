import ProSto.Conditioning.SourceConditionalMultiplierPositivePullout
import ProSto.Conditioning.SourceConditionalIntegrablePositiveVersions

/-! Real nonnegative extraction derived from positive extended extraction.
All finite mean / version identifications are consequences of source L1,
not additional conditional-moment or product-integrability contracts. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourcePositiveCandidate_ofReal_eq_signed
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ)
    (hm : Measurable[mΩ] X) (hX : Integrable X P) (hpos : 0 ≤ᵐ[P] X) :
    sourcePositiveConditionalCandidate P B hB (fun ω => ENNReal.ofReal (X ω))
      (ENNReal.measurable_ofReal.comp hm) =ᵐ[P]
      fun ω => ENNReal.ofReal (sourceSignedConditionalCandidate P B hB X hX ω) := by
  letI : MeasurableSpace Ω := mΩ
  exact (sourcePositiveCandidate_congr_ae P B hB _ _
    (ENNReal.measurable_ofReal.comp hm) (sourceIntegrableOfReal_measurable P X hX)
    (sourceIntegrableOfReal_ae_eq P X hX).symm).trans
    (sourcePositiveOfIntegrable_ae_eq_ofReal_signed P B hB X hX hpos)

 theorem sourceSignedCandidate_nonnegative_multiplier_pullout
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ)
    (hmX : Measurable[mΩ] X) (hZ : Measurable[B] Z)
    (hX : Integrable X P) (hXZ : Integrable (fun ω => X ω*Z ω) P)
    (hXp : 0 ≤ᵐ[P] X) (hZp : 0 ≤ᵐ[P] Z) :
    sourceSignedConditionalCandidate P B hB (fun ω => X ω*Z ω) hXZ =ᵐ[P]
      fun ω => Z ω*sourceSignedConditionalCandidate P B hB X hX ω := by
  letI : MeasurableSpace Ω := mΩ
  have hmZ : Measurable[mΩ] Z := hZ.mono hB le_rfl
  have hmXZ : Measurable[mΩ] (fun ω => X ω*Z ω) := hmX.mul hmZ
  have hmZp : Measurable[B] (fun ω => ENNReal.ofReal (Z ω)) := by
    letI : MeasurableSpace Ω := B
    exact ENNReal.measurable_ofReal.comp hZ
  have hprod : (fun ω => ENNReal.ofReal (X ω)*ENNReal.ofReal (Z ω)) =ᵐ[P]
      fun ω => ENNReal.ofReal (X ω*Z ω) := by
    filter_upwards [hXp] with ω hp using (ENNReal.ofReal_mul hp).symm
  have hXZp : 0 ≤ᵐ[P] (fun ω => X ω*Z ω) := by
    filter_upwards [hXp,hZp] with ω hx hz using mul_nonneg hx hz
  have heProd := (sourcePositiveCandidate_congr_ae P B hB _ _
    ((ENNReal.measurable_ofReal.comp hmX).mul (ENNReal.measurable_ofReal.comp hmZ))
    (ENNReal.measurable_ofReal.comp hmXZ) hprod).trans
    (sourcePositiveCandidate_ofReal_eq_signed P B hB _ hmXZ hXZ hXZp)
  have hxCE := sourcePositiveCandidate_ofReal_eq_signed P B hB X hmX hX hXp
  have hp := sourcePositiveCandidate_multiplier_pullout P B hB
    (fun ω => ENNReal.ofReal (X ω)) (ENNReal.measurable_ofReal.comp hmX)
    (fun ω => ENNReal.ofReal (Z ω)) hmZp
  have hCEp := sourceSignedCandidate_nonneg P B hB X hX hXp
  have hCEXZp := sourceSignedCandidate_nonneg P B hB _ hXZ hXZp
  filter_upwards [hp,heProd,hxCE,hZp,hCEp,hCEXZp] with ω hp he hx hz hce hcez
  change sourcePositiveConditionalCandidate P B hB
    (fun ω => ENNReal.ofReal (X ω)*ENNReal.ofReal (Z ω))
    ((ENNReal.measurable_ofReal.comp hmX).mul (ENNReal.measurable_ofReal.comp hmZ)) ω = _ at he
  rw [he,hx] at hp
  have ht := congrArg ENNReal.toReal hp
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hz,ENNReal.toReal_ofReal hce,
    ENNReal.toReal_ofReal hcez] using ht

end ProSto.Conditioning
