import ProSto.Conditioning.SourceConvexArchiveExtendedNegativePart
import ProSto.Conditioning.SourceConvexArchiveExtendedFiniteGapBridge
import ProSto.Conditioning.SourceConvexArchiveExtendedInfiniteModel
import ProSto.Conditioning.SourceConvexArchiveSquareSpecialization

/-! Labelled extended-moment Jensen-gap companion for archive663–664.
The source L2 input and arbitrary finite convex phi are retained WITHOUT
assuming phi(X) integrable. Actual normalized positive moments, gaps and
dispersion may be infinite. The ambiguous archive is not diagnosed as false;
convex translation-loss minimization is a separate reading/counterexample. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexArchive_extended_L2_companion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    letI : MeasurableSpace Ω := mΩ
    let hi := hX.integrable (by norm_num)
    Measurable[B] (sourceConvexArchiveExtendedConditionalGap P B hB X hi φ hφ) ∧
      (ENNReal.ofReal (sourceConvexExtendedRemainder φ hφ (∫ ω,X ω ∂P)) ≤
        ∫⁻ ω,ENNReal.ofReal (sourceConvexExtendedRemainder φ hφ (X ω)) ∂P) ∧
      (sourceConvexArchiveExtendedDispersion P X φ hφ=
        (∫⁻ ω,sourceConvexArchiveExtendedConditionalGap P B hB X hi φ hφ ω ∂P)+
          sourceConvexArchiveExtendedDispersion P (sourceSignedConditionalCandidate P B hB X hi) φ hφ) := by
  letI : MeasurableSpace Ω := mΩ
  dsimp only
  exact ⟨sourceConvexExtended_conditional_gap_measurable P B hB X (hX.integrable (by norm_num)) φ hφ,
    sourceConvexExtended_unconditional_jensen P X (hX.integrable (by norm_num)) _ (sourceConvexExtended_remainder_convex φ hφ),
    sourceConvexArchive_extended_total_dispersion P B hB X (hX.integrable (by norm_num)) φ hφ⟩

theorem sourceConvexArchive_extended_square_dispersion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) :
    sourceConvexArchiveExtendedDispersion P X (fun x => x^2)
      ((show Even (2:ℕ) from ⟨1,by norm_num⟩).convexOn_pow)=ENNReal.ofReal (variance X P) := by
  rw [sourceConvexExtended_finite_dispersion P X (hX.integrable (by norm_num)) _ _ hX.integrable_sq,
    sourceConvexArchive_square_dispersion P X hX]

theorem sourceConvexArchive_extended_square_conditional_gap
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
    letI : MeasurableSpace Ω := mΩ
    sourceConvexArchiveExtendedConditionalGap P B hB X (hX.integrable (by norm_num))
      (fun x => x^2) ((show Even (2:ℕ) from ⟨1,by norm_num⟩).convexOn_pow) =ᵐ[P]
      fun ω => ENNReal.ofReal (sourceConditionalVariance P B hB X hX ω) := by
  letI : MeasurableSpace Ω := mΩ
  exact sourceConvexExtended_finite_conditional_gap P B hB X (hX.integrable (by norm_num)) _ _ hX.integrable_sq

end ProSto.Conditioning
