import ProSto.Conditioning.SourceConvexArchiveExtendedObjects

/-! Extended total Jensen dispersion on the full finite-convex/L1 input
class. Actual lintegrals and finite deterministic centering are used; no
subtraction of two infinite quantities, moment factorization, or desired
decomposition contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexExtended_moment_decomposition
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    letI : MeasurableSpace Ω := mΩ
    (∫⁻ ω, ENNReal.ofReal (sourceConvexExtendedRemainder φ hφ (X ω)) ∂P)=
      (∫⁻ ω, sourceConvexArchiveExtendedConditionalGap P B hB X hi φ hφ ω ∂P)+
        ∫⁻ ω, ENNReal.ofReal (sourceConvexExtendedRemainder φ hφ
          (sourceSignedConditionalCandidate P B hB X hi ω)) ∂P := by
  letI : MeasurableSpace Ω := mΩ
  have hj := sourceConvexExtended_jensen P B hB X hi _
    (sourceConvexExtended_remainder_convex φ hφ)
  have he : sourcePositiveConditionalAECandidate P B hB
      (fun ω => ENNReal.ofReal (sourceConvexExtendedRemainder φ hφ (X ω)))
      (sourceConvexExtended_input_aemeasurable P X hi φ hφ) =ᵐ[P]
      fun ω => sourceConvexArchiveExtendedConditionalGap P B hB X hi φ hφ ω+
        ENNReal.ofReal (sourceConvexExtendedRemainder φ hφ (sourceSignedConditionalCandidate P B hB X hi ω)) := by
    filter_upwards [hj] with ω hj
    exact (tsub_add_cancel_of_le hj).symm
  calc
    _ = ∫⁻ ω, sourcePositiveConditionalAECandidate P B hB
        (fun ω => ENNReal.ofReal (sourceConvexExtendedRemainder φ hφ (X ω)))
        (sourceConvexExtended_input_aemeasurable P X hi φ hφ) ω ∂P :=
      (sourceConvexExtended_positive_lintegral P B hB _ _).symm
    _ = _ := (lintegral_congr_ae he).trans
      (lintegral_add_left ((sourceConvexExtended_conditional_gap_measurable P B hB X hi φ hφ).mono hB le_rfl) _)

theorem sourceConvexArchive_extended_total_dispersion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    letI : MeasurableSpace Ω := mΩ
    sourceConvexArchiveExtendedDispersion P X φ hφ=
      (∫⁻ ω, sourceConvexArchiveExtendedConditionalGap P B hB X hi φ hφ ω ∂P)+
        sourceConvexArchiveExtendedDispersion P (sourceSignedConditionalCandidate P B hB X hi) φ hφ := by
  letI : MeasurableSpace Ω := mΩ
  have hs := (sourceSignedCandidate_properties P B hB X hi).2.1
  have hb := sourceConvexExtended_unconditional_jensen P _ hs _
    (sourceConvexExtended_remainder_convex φ hφ)
  rw [sourceSignedCandidate_integral P B hB X hi] at hb
  unfold sourceConvexArchiveExtendedDispersion
  rw [sourceConvexExtended_moment_decomposition P B hB X hi φ hφ,
    sourceSignedCandidate_integral P B hB X hi]
  exact (by simpa only [add_comm] using
    (ENNReal.sub_add_eq_add_sub hb ENNReal.ofReal_ne_top).symm)

end ProSto.Conditioning
