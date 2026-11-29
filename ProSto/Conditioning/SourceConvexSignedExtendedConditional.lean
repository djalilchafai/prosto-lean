import ProSto.Conditioning.SourceConvexSignedExtendedObjects

/-! Original-P AE signed extended conditional Jensen difference. All finite
negative-part and shift domains are derived from convexity and original L1. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexSignedExtended_image_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) : AEMeasurable (fun ω => φ (X ω)) P :=
  (continuousOn_univ.mp (hφ.continuousOn isOpen_univ)).measurable.comp_aemeasurable hi.aemeasurable

theorem sourceConvexSignedExtended_positive_remainder_identity
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) (x : ℝ) :
    max (φ x) 0-sourceConvexExtendedRemainder φ hφ x=
      max (-φ x) 0+((sourceConvexExtendedSupport φ hφ).1*x+(sourceConvexExtendedSupport φ hφ).2) := by
  have h := max_zero_sub_max_neg_zero_eq_self (φ x)
  unfold sourceConvexExtendedRemainder
  linarith

theorem sourceConvexSignedExtended_positive_remainder_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hi : Integrable X P) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    Integrable (fun ω => max (φ (X ω)) 0-sourceConvexExtendedRemainder φ hφ (X ω)) P := by
  simp_rw [sourceConvexSignedExtended_positive_remainder_identity]
  exact (sourceConvexExtended_negative_part_integrable P X hi φ hφ).add
    ((hi.const_mul _).add (integrable_const _))

theorem sourceConvexSignedExtended_difference_conditional
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    letI : MeasurableSpace Ω := mΩ
    (fun ω => sourceSignedConditionalCandidate P B hB
      (fun ω => max (φ (X ω)) 0-sourceConvexExtendedRemainder φ hφ (X ω))
      (sourceConvexSignedExtended_positive_remainder_integrable P X hi φ hφ) ω-
      sourceSignedConditionalCandidate P B hB (fun ω => max (-φ (X ω)) 0)
        (sourceConvexExtended_negative_part_integrable P X hi φ hφ) ω) =ᵐ[P]
      fun ω => (sourceConvexExtendedSupport φ hφ).1*sourceSignedConditionalCandidate P B hB X hi ω+
        (sourceConvexExtendedSupport φ hφ).2 := by
  letI : MeasurableSpace Ω := mΩ
  let a := (sourceConvexExtendedSupport φ hφ).1
  let b := (sourceConvexExtendedSupport φ hφ).2
  have hn := sourceConvexExtended_negative_part_integrable P X hi φ hφ
  have hl : Integrable (fun ω => a*X ω+b) P := (hi.const_mul a).add (integrable_const b)
  have hd := sourceConvexSignedExtended_positive_remainder_integrable P X hi φ hφ
  have he : (fun ω => max (φ (X ω)) 0-sourceConvexExtendedRemainder φ hφ (X ω)) =ᵐ[P]
      fun ω => max (-φ (X ω)) 0+(a*X ω+b) :=
    Eventually.of_forall fun ω => sourceConvexSignedExtended_positive_remainder_identity φ hφ (X ω)
  have hc := sourceSignedCandidate_congr_ae P B hB _ _ hd (hn.add hl) he
  have ha := sourceSignedCandidate_add P B hB _ _ hn hl
  have hf := sourceSignedCandidate_affine P B hB X hi a b
  filter_upwards [hc,ha,hf] with ω hc ha hf
  change _=a*sourceSignedConditionalCandidate P B hB X hi ω+b
  have hsum := hc.trans ha
  have hfull := hsum.trans (congrArg (fun r => sourceSignedConditionalCandidate P B hB (fun ω => max (-φ (X ω)) 0) hn ω+r) hf)
  rw [hfull]
  ring

theorem sourceConvexSignedExtended_conditional_remainder
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    letI : MeasurableSpace Ω := mΩ
    sourceSignedExtendedConditionalExpectation P B hB (fun ω => φ (X ω))
      (sourceConvexSignedExtended_image_aemeasurable P X hi φ hφ)
      (sourceConvexExtended_negative_part_integrable P X hi φ hφ) =ᵐ[P]
      fun ω => (sourcePositiveConditionalAECandidate P B hB
        (fun ω => ENNReal.ofReal (sourceConvexExtendedRemainder φ hφ (X ω)))
        (sourceConvexExtended_input_aemeasurable P X hi φ hφ) ω).toEReal+
        (((sourceConvexExtendedSupport φ hφ).1*sourceSignedConditionalCandidate P B hB X hi ω+
          (sourceConvexExtendedSupport φ hφ).2 : ℝ) : EReal) := by
  letI : MeasurableSpace Ω := mΩ
  have hs := sourceSignedExtendedConditional_remainder_shift P B hB (fun ω => φ (X ω))
    (fun ω => sourceConvexExtendedRemainder φ hφ (X ω))
    (sourceConvexSignedExtended_image_aemeasurable P X hi φ hφ)
    ((sourceConvexExtended_remainder_continuous φ hφ).measurable.comp_aemeasurable hi.aemeasurable)
    (Eventually.of_forall fun ω => sourceConvexExtended_remainder_nonnegative φ hφ (X ω))
    (sourceConvexExtended_negative_part_integrable P X hi φ hφ)
    (sourceConvexSignedExtended_positive_remainder_integrable P X hi φ hφ)
  filter_upwards [hs,sourceConvexSignedExtended_difference_conditional P B hB X hi φ hφ] with ω hs hd
  rw [hd] at hs
  exact hs

theorem sourceConvexSignedExtended_conditional_gap
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    letI : MeasurableSpace Ω := mΩ
    (fun ω => (sourceConvexArchiveExtendedConditionalGap P B hB X hi φ hφ ω).toEReal) =ᵐ[P]
      fun ω => sourceSignedExtendedConditionalExpectation P B hB (fun ω => φ (X ω))
        (sourceConvexSignedExtended_image_aemeasurable P X hi φ hφ)
        (sourceConvexExtended_negative_part_integrable P X hi φ hφ) ω-
        (φ (sourceSignedConditionalCandidate P B hB X hi ω) : EReal) := by
  letI : MeasurableSpace Ω := mΩ
  have hj := sourceConvexExtended_jensen P B hB X hi (sourceConvexExtendedRemainder φ hφ)
    (sourceConvexExtended_remainder_convex φ hφ)
  filter_upwards [sourceConvexSignedExtended_conditional_remainder P B hB X hi φ hφ,hj] with ω hs hj
  rw [hs]
  exact (sourceConvexSignedExtended_center _ _ _ _
    (sourceConvexExtended_remainder_nonnegative φ hφ _) hj
    (by unfold sourceConvexExtendedRemainder; ring)).symm

end ProSto.Conditioning
