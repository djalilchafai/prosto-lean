import ProSto.Conditioning.SourceConvexArchiveNormalizationConditionalInvariance
import ProSto.Conditioning.SourceConvexArchiveNormalizationDispersion

/-! Canonical extended Jensen-dispersion objects: every valid affine
normalization gives the SAME actual dispersion and AE conditional gap,
including infinite convex moments. The decomposition is transported to
any normalization without an additional integrability assumption. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexArchive_affine_gap_eq_canonical
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) (a b : ℝ) (hl : ∀ x, a*x+b ≤ φ x) :
    letI : MeasurableSpace Ω := mΩ
    sourceConvexArchiveAffineConditionalGap P B hB X hi φ hφ a b =ᵐ[P]
      sourceConvexArchiveExtendedConditionalGap P B hB X hi φ hφ := by
  letI : MeasurableSpace Ω := mΩ
  exact sourceConvexArchive_affine_conditional_gap_invariant P B hB X hi φ hφ a b
    (sourceConvexExtendedSupport φ hφ).1 (sourceConvexExtendedSupport φ hφ).2 hl
    (sourceConvexExtended_support_le φ hφ)

theorem sourceConvexArchive_affine_dispersion_invariant
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hi : Integrable X P) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ)
    (a b c d : ℝ) (hab : ∀ x,a*x+b ≤ φ x) (hcd : ∀ x,c*x+d ≤ φ x) :
    sourceConvexArchiveAffineDispersion P X φ a b=sourceConvexArchiveAffineDispersion P X φ c d :=
  (sourceConvexArchive_affine_dispersion_eq_canonical P X hi φ hφ a b hab).trans
    (sourceConvexArchive_affine_dispersion_eq_canonical P X hi φ hφ c d hcd).symm

theorem sourceConvexArchive_affine_total_dispersion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) (a b : ℝ) (hl : ∀ x,a*x+b ≤ φ x) :
    letI : MeasurableSpace Ω := mΩ
    sourceConvexArchiveAffineDispersion P X φ a b=
      (∫⁻ ω,sourceConvexArchiveAffineConditionalGap P B hB X hi φ hφ a b ω ∂P)+
        sourceConvexArchiveAffineDispersion P (sourceSignedConditionalCandidate P B hB X hi) φ a b := by
  letI : MeasurableSpace Ω := mΩ
  have hs := (sourceSignedCandidate_properties P B hB X hi).2.1
  have hg := sourceConvexArchive_affine_gap_eq_canonical P B hB X hi φ hφ a b hl
  calc
    _ = sourceConvexArchiveExtendedDispersion P X φ hφ :=
      sourceConvexArchive_affine_dispersion_eq_canonical P X hi φ hφ a b hl
    _ = _ := sourceConvexArchive_extended_total_dispersion P B hB X hi φ hφ
    _ = _ := by rw [←lintegral_congr_ae hg,
      ←sourceConvexArchive_affine_dispersion_eq_canonical P _ hs φ hφ a b hl]

end ProSto.Conditioning
