import ProSto.Conditioning.SourceConvexArchiveNormalizationConditionalShift

/-! Full original-L1 affine-normalization invariance of the actual extended
conditional Jensen gap. Both affine minorants are arbitrary and validated
pointwise; infinite conditional convex moments remain allowed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexArchive_affine_conditional_gap_invariant
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) (a b c d : ℝ)
    (hab : ∀ x, a*x+b ≤ φ x) (hcd : ∀ x, c*x+d ≤ φ x) :
    letI : MeasurableSpace Ω := mΩ
    sourceConvexArchiveAffineConditionalGap P B hB X hi φ hφ a b =ᵐ[P]
      sourceConvexArchiveAffineConditionalGap P B hB X hi φ hφ c d := by
  letI : MeasurableSpace Ω := mΩ
  let u := fun ω => sourceConvexArchiveAffineRemainder φ a b (X ω)
  let v := fun ω => sourceConvexArchiveAffineRemainder φ c d (X ω)
  have hu : AEMeasurable u P :=
    (sourceConvexNormalization_continuous φ hφ a b).measurable.comp_aemeasurable hi.aemeasurable
  have hv : AEMeasurable v P :=
    (sourceConvexNormalization_continuous φ hφ c d).measurable.comp_aemeasurable hi.aemeasurable
  have hpu : 0 ≤ᵐ[P] u := Eventually.of_forall fun ω => sourceConvexNormalization_nonnegative φ a b hab (X ω)
  have hpv : 0 ≤ᵐ[P] v := Eventually.of_forall fun ω => sourceConvexNormalization_nonnegative φ c d hcd (X ω)
  have hb := sourceConvexNormalization_conditional_balance P B hB u v hu hv hpu hpv
    (sourceConvexNormalization_difference_integrable P X hi φ a b c d)
  have hs := sourceConvexNormalization_difference_conditional P B hB X hi φ a b c d
  filter_upwards [hb,hs] with ω hb hs
  rcases hb with ⟨hp,hn,hparts,hadd⟩
  have hc : sourceConvexArchiveAffineRemainder φ a b (sourceSignedConditionalCandidate P B hB X hi ω)+
      sourceSignedConditionalCandidate P B hB (fun ω => max (-(u ω-v ω)) 0)
        (sourceConvexNormalization_difference_integrable P X hi φ a b c d).neg.pos_part ω =
      sourceConvexArchiveAffineRemainder φ c d (sourceSignedConditionalCandidate P B hB X hi ω)+
      sourceSignedConditionalCandidate P B hB (fun ω => max (u ω-v ω) 0)
        (sourceConvexNormalization_difference_integrable P X hi φ a b c d).pos_part ω := by
    linarith
  exact sourceConvexNormalization_finite_sub_congr _ _ _ _ _ _
    (sourceConvexNormalization_nonnegative φ a b hab _) (sourceConvexNormalization_nonnegative φ c d hcd _)
    hn hp hadd hc

end ProSto.Conditioning
