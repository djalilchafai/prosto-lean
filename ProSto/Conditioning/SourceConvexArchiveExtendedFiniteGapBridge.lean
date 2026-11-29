import ProSto.Conditioning.SourceConvexArchiveExtendedFiniteMomentBridge

/-! The actual extended conditional gap agrees with the finite companion
on its exact domain; the affine normalization cancels from the result. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexExtended_finite_conditional_gap
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) (hφX : Integrable (fun ω => φ (X ω)) P) :
    letI : MeasurableSpace Ω := mΩ
    sourceConvexArchiveExtendedConditionalGap P B hB X hi φ hφ =ᵐ[P]
      fun ω => ENNReal.ofReal (sourceConvexArchiveConditionalGap P B hB X φ hi hφX ω) := by
  letI : MeasurableSpace Ω := mΩ
  let R := fun ω => sourceConvexExtendedRemainder φ hφ (X ω)
  have hr : Integrable R P := sourceConvexExtended_remainder_integrable P X hi φ hφ hφX
  have hc := sourcePositiveAECandidate_eq_raw P B hB (fun ω => ENNReal.ofReal (R ω))
    (sourceIntegrableOfReal P R hr) (sourceConvexExtended_input_aemeasurable P X hi φ hφ)
    (sourceIntegrableOfReal_measurable P R hr) (sourceIntegrableOfReal_ae_eq P R hr).symm
  have hd := sourcePositiveOfIntegrable_ae_eq_ofReal_signed P B hB R hr
    (Eventually.of_forall fun ω => sourceConvexExtended_remainder_nonnegative φ hφ (X ω))
  have ha := sourceConvexExtended_remainder_conditional_affine P B hB X hi φ hφ hφX
  filter_upwards [hc,hd,ha] with ω hc hd ha
  unfold sourceConvexArchiveExtendedConditionalGap
  rw [hc,hd,←ENNReal.ofReal_sub _ (sourceConvexExtended_remainder_nonnegative φ hφ _),ha]
  congr 1
  unfold sourceConvexExtendedRemainder sourceConvexArchiveConditionalGap
  ring

end ProSto.Conditioning
