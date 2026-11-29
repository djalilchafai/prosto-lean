import ProSto.Conditioning.SourceConvexArchiveNormalizationObjects

/-! The actual difference of two affine remainders has the source affine
conditional mean, with no moment hypothesis on either convex remainder. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexNormalization_difference_conditional
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (a b c d : ℝ) :
    letI : MeasurableSpace Ω := mΩ
    sourceSignedConditionalCandidate P B hB
      (fun ω => sourceConvexArchiveAffineRemainder φ a b (X ω)-sourceConvexArchiveAffineRemainder φ c d (X ω))
      (sourceConvexNormalization_difference_integrable P X hi φ a b c d) =ᵐ[P]
      fun ω => sourceConvexArchiveAffineRemainder φ a b (sourceSignedConditionalCandidate P B hB X hi ω)-
        sourceConvexArchiveAffineRemainder φ c d (sourceSignedConditionalCandidate P B hB X hi ω) := by
  letI : MeasurableSpace Ω := mΩ
  have he : (fun ω => sourceConvexArchiveAffineRemainder φ a b (X ω)-
      sourceConvexArchiveAffineRemainder φ c d (X ω)) =ᵐ[P] fun ω => (c-a)*X ω+(d-b) :=
    Eventually.of_forall fun ω => by unfold sourceConvexArchiveAffineRemainder; ring
  have hc := sourceSignedCandidate_congr_ae P B hB _ _
    (sourceConvexNormalization_difference_integrable P X hi φ a b c d)
    ((hi.const_mul (c-a)).add (integrable_const (d-b))) he
  filter_upwards [hc,sourceSignedCandidate_affine P B hB X hi (c-a) (d-b)] with ω hc ha
  calc
    _ = _ := hc
    _ = _ := ha
    _ = _ := by unfold sourceConvexArchiveAffineRemainder; ring

end ProSto.Conditioning
