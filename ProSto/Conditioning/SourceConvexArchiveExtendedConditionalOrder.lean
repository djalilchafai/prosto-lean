import ProSto.Conditioning.SourceConditionalMultiplierPositiveVersions
import ProSto.Conditioning.SourceConditionalIntegrablePositiveVersions

/-! Extended nonnegative conditional order on the actual original-P
source construction. No completeness or finite positive mean is assumed. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexExtended_positive_mono
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (U V : Ω → ℝ≥0∞)
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (huv : U ≤ᵐ[P] V) :
    sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB U hU ≤ᵐ[P]
      sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB V hV := by
  letI : MeasurableSpace Ω := mΩ
  apply sourcePositiveCandidate_mono P B hB _ _ hU.measurable_mk hV.measurable_mk
  filter_upwards [hU.ae_eq_mk,hV.ae_eq_mk,huv] with ω hu hv huv
  rwa [←hu,←hv]

theorem sourceConvexExtended_positive_lintegral
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (U : Ω → ℝ≥0∞)
    (hU : AEMeasurable U P) :
    (∫⁻ ω, sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB U hU ω ∂P)=∫⁻ ω,U ω ∂P := by
  letI : MeasurableSpace Ω := mΩ
  have h := sourcePositiveAECandidate_multiplier_approximation P B hB U (fun _ => 1) hU measurable_const
  simpa only [mul_one] using h.symm

theorem sourceConvexExtended_signed_positive_order
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (u : Ω → ℝ) (hi : Integrable u P)
    (V : Ω → ℝ≥0∞) (hV : AEMeasurable V P)
    (huv : (fun ω => ENNReal.ofReal (u ω)) ≤ᵐ[P] V) :
    (fun ω => ENNReal.ofReal (sourceSignedConditionalCandidate P B hB u hi ω)) ≤ᵐ[P]
      sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB V hV := by
  letI : MeasurableSpace Ω := mΩ
  let up := fun ω => max (u ω) 0
  have hip : Integrable up P := hi.pos_part
  have hnon : 0 ≤ᵐ[P] up := Eventually.of_forall fun _ => le_max_right _ _
  have hm := sourceSignedCandidate_mono P B hB u up hi hip
    (Eventually.of_forall fun _ => le_max_left _ _)
  have he := sourcePositiveOfIntegrable_ae_eq_ofReal_signed P B hB up hip hnon
  have hv : sourceIntegrableOfReal P up hip ≤ᵐ[P] V := by
    filter_upwards [sourceIntegrableOfReal_ae_eq P up hip,huv] with ω he huv
    rw [he]
    change ENNReal.ofReal (max (u ω) 0) ≤ V ω
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left (show (0:ℝ≥0∞) ≤ ENNReal.ofReal (u ω) from bot_le)]
    exact huv
  have ho := sourceConvexExtended_positive_mono P B hB _ V
    (sourceIntegrableOfReal_measurable P up hip).aemeasurable hV hv
  have hr := sourcePositiveAECandidate_eq_raw P B hB _ _
    (sourceIntegrableOfReal_measurable P up hip).aemeasurable
    (sourceIntegrableOfReal_measurable P up hip) EventuallyEq.rfl
  filter_upwards [hm,he,ho,hr] with ω hm he ho hr
  exact (ENNReal.ofReal_le_ofReal hm).trans (by rwa [hr,he] at ho)

end ProSto.Conditioning
