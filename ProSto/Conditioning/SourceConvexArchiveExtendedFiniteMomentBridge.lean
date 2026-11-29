import ProSto.Conditioning.SourceConvexArchiveExtendedDecomposition
import ProSto.Conditioning.SourceConvexArchiveFiniteDecomposition
import ProSto.Conditioning.SourceSignedConditionalNormBounds

/-! Exact compatibility of the extended normalization with the accepted
finite-moment Jensen dispersion. The extra moment is used only for this
identification, never as a premise of the extended decomposition. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexExtended_remainder_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hi : Integrable X P) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ)
    (hφX : Integrable (fun ω => φ (X ω)) P) :
    Integrable (fun ω => sourceConvexExtendedRemainder φ hφ (X ω)) P :=
  hφX.sub ((hi.const_mul (sourceConvexExtendedSupport φ hφ).1).add
    (integrable_const (sourceConvexExtendedSupport φ hφ).2))

theorem sourceConvexExtended_finite_dispersion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hi : Integrable X P) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ)
    (hφX : Integrable (fun ω => φ (X ω)) P) :
    sourceConvexArchiveExtendedDispersion P X φ hφ=
      ENNReal.ofReal (sourceConvexArchiveDispersion P X φ) := by
  have hr := sourceConvexExtended_remainder_integrable P X hi φ hφ hφX
  have hp := sourceConvexExtended_remainder_nonnegative φ hφ
  unfold sourceConvexArchiveExtendedDispersion
  rw [←ofReal_integral_eq_lintegral_ofReal hr (Eventually.of_forall fun ω => hp (X ω)),
    ←ENNReal.ofReal_sub _ (hp (∫ ω,X ω ∂P))]
  congr 1
  unfold sourceConvexExtendedRemainder sourceConvexArchiveDispersion
  have haff : Integrable (fun ω => (sourceConvexExtendedSupport φ hφ).1*X ω+
      (sourceConvexExtendedSupport φ hφ).2) P :=
    (hi.const_mul _).add (integrable_const _)
  rw [integral_sub hφX haff]
  have ha := integral_add (hi.const_mul (sourceConvexExtendedSupport φ hφ).1)
    (integrable_const (sourceConvexExtendedSupport φ hφ).2 : Integrable (fun _ : Ω => _) P)
  change (∫ ω,(sourceConvexExtendedSupport φ hφ).1*X ω+(sourceConvexExtendedSupport φ hφ).2 ∂P)=_ at ha
  rw [ha,integral_const_mul,integral_const]
  simp only [probReal_univ,one_smul]
  ring

theorem sourceConvexExtended_remainder_conditional_affine
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) (hφX : Integrable (fun ω => φ (X ω)) P) :
    letI : MeasurableSpace Ω := mΩ
    sourceSignedConditionalCandidate P B hB
      (fun ω => sourceConvexExtendedRemainder φ hφ (X ω))
      (sourceConvexExtended_remainder_integrable P X hi φ hφ hφX) =ᵐ[P]
      fun ω => sourceSignedConditionalCandidate P B hB (fun ω => φ (X ω)) hφX ω-
        ((sourceConvexExtendedSupport φ hφ).1*sourceSignedConditionalCandidate P B hB X hi ω+
          (sourceConvexExtendedSupport φ hφ).2) := by
  letI : MeasurableSpace Ω := mΩ
  have hs := sourceSignedCandidate_sub P B hB (fun ω => φ (X ω))
    (fun ω => (sourceConvexExtendedSupport φ hφ).1*X ω+(sourceConvexExtendedSupport φ hφ).2)
    hφX ((hi.const_mul _).add (integrable_const _))
  have ha := sourceSignedCandidate_affine P B hB X hi (sourceConvexExtendedSupport φ hφ).1
    (sourceConvexExtendedSupport φ hφ).2
  filter_upwards [hs,ha] with ω hs ha
  exact hs.trans (by rw [ha])

end ProSto.Conditioning
