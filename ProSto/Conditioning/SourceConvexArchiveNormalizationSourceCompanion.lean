import ProSto.Conditioning.SourceConvexArchiveNormalizationPositiveInterpretation
import ProSto.Conditioning.SourceConvexArchiveLossBoundary

/-! Canonical extended Jensen-dispersion reading of archive663–664, with
original L2 X and arbitrary finite convex phi, including infinite moments.
Affine-minorant independence is now proved on the FULL domain. The actual
square/conditional-variance specialization and the distinct false arbitrary
translation-loss-minimizer reading are retained explicitly. No source text
or unqualified unique-reading assertion is substituted. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexArchive_canonical_extended_L2_interpretation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    letI : MeasurableSpace Ω := mΩ
    let hi := hX.integrable (by norm_num)
    (∀ a b : ℝ, (∀ x,a*x+b ≤ φ x) →
      sourceConvexArchiveAffineConditionalGap P B hB X hi φ hφ a b =ᵐ[P]
        sourceConvexArchiveExtendedConditionalGap P B hB X hi φ hφ) ∧
    (∀ a b : ℝ, (∀ x,a*x+b ≤ φ x) →
      sourceConvexArchiveAffineDispersion P X φ a b=sourceConvexArchiveExtendedDispersion P X φ hφ) ∧
    (sourceConvexArchiveExtendedDispersion P X φ hφ=
      (∫⁻ ω,sourceConvexArchiveExtendedConditionalGap P B hB X hi φ hφ ω ∂P)+
        sourceConvexArchiveExtendedDispersion P (sourceSignedConditionalCandidate P B hB X hi) φ hφ) := by
  letI : MeasurableSpace Ω := mΩ
  dsimp only
  exact ⟨fun a b h => sourceConvexArchive_affine_gap_eq_canonical P B hB X (hX.integrable (by norm_num)) φ hφ a b h,
    fun a b h => sourceConvexArchive_affine_dispersion_eq_canonical P X (hX.integrable (by norm_num)) φ hφ a b h,
    sourceConvexArchive_extended_total_dispersion P B hB X (hX.integrable (by norm_num)) φ hφ⟩

theorem sourceConvexArchive_arbitrary_affine_square_dispersion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) (a b : ℝ) (hl : ∀ x,a*x+b ≤ x^2) :
    sourceConvexArchiveAffineDispersion P X (fun x => x^2) a b=ENNReal.ofReal (variance X P) :=
  (sourceConvexArchive_affine_dispersion_eq_canonical P X (hX.integrable (by norm_num)) _
    ((show Even (2:ℕ) from ⟨1,by norm_num⟩).convexOn_pow) a b hl).trans
      (sourceConvexArchive_extended_square_dispersion P X hX)

theorem sourceConvexArchive_arbitrary_affine_square_conditional_gap
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P)
    (a b : ℝ) (hl : ∀ x,a*x+b ≤ x^2) :
    letI : MeasurableSpace Ω := mΩ
    sourceConvexArchiveAffineConditionalGap P B hB X (hX.integrable (by norm_num)) (fun x => x^2)
      ((show Even (2:ℕ) from ⟨1,by norm_num⟩).convexOn_pow) a b =ᵐ[P]
      fun ω => ENNReal.ofReal (sourceConditionalVariance P B hB X hX ω) := by
  letI : MeasurableSpace Ω := mΩ
  exact (sourceConvexArchive_affine_gap_eq_canonical P B hB X (hX.integrable (by norm_num)) _
    ((show Even (2:ℕ) from ⟨1,by norm_num⟩).convexOn_pow) a b hl).trans
      (sourceConvexArchive_extended_square_conditional_gap P B hB X hX)

theorem sourceConvexArchive_translation_loss_reading_boundary :
    ¬∀ c : ℝ, sourceConvexArchiveAbsoluteLoss
      (∫ i,sourceConvexArchiveLossInput i ∂sourceConvexArchiveLossProbability) ≤ sourceConvexArchiveAbsoluteLoss c :=
  sourceConvexArchive_mean_not_absolute_loss_minimizer

end ProSto.Conditioning
