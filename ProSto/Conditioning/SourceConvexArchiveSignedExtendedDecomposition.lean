import ProSto.Conditioning.SourceConvexSignedExtendedCompanion
import ProSto.Conditioning.SourceConvexArchiveExtendedSourceCompanion

/-! Labelled signed-extended Jensen-gap decomposition for the archived convex
generalization. The finite convex function is applied on the original L2
domain; negative-part integrability is derived. The source archive remains
ambiguous, so this theorem records one precise extended object convention. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexArchive_signed_extended_gap_decomposition
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    letI : MeasurableSpace Ω := mΩ
    let C := sourceSignedConditionalCandidate P B hB X (hX.integrable (by norm_num))
    sourceSignedExtendedExpectation P (fun ω => φ (X ω)) -
        (φ (∫ ω, X ω ∂P) : EReal) =
      (∫⁻ ω, sourceConvexArchiveExtendedConditionalGap P B hB X
        (hX.integrable (by norm_num)) φ hφ ω ∂P).toEReal +
        (sourceSignedExtendedExpectation P (fun ω => φ (C ω)) -
          (φ (∫ ω, X ω ∂P) : EReal)) := by
  letI : MeasurableSpace Ω := mΩ
  dsimp only
  let hi := hX.integrable (by norm_num)
  let C := sourceSignedConditionalCandidate P B hB X hi
  have hC : Integrable C P := (sourceSignedCandidate_properties P B hB X hi).2.1
  have hmean : (∫ ω, C ω ∂P) = ∫ ω, X ω ∂P :=
    sourceSignedCandidate_integral P B hB X hi
  have hdisp := sourceConvexArchive_extended_total_dispersion P B hB X hi φ hφ
  have hdispE := congrArg ENNReal.toEReal hdisp
  have hx := sourceConvexArchive_signed_extended_L2_companion P B hB X hX φ hφ
  have hz := sourceConvexArchive_signed_extended_L1_companion P B hB C hC φ hφ
  rcases hx with ⟨hx, _⟩
  rcases hz with ⟨_, _, _, _, _, _, hz, _⟩
  rw [EReal.coe_ennreal_add] at hdispE
  rw [hx, hz, hmean] at hdispE
  exact hdispE

end ProSto.Conditioning
