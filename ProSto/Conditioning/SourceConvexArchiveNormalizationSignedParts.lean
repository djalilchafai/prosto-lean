import ProSto.Conditioning.SourceConvexArchiveNormalizationPositiveAdd
import ProSto.Conditioning.SourceSignedConditionalNormBounds

/-! Actual positive/negative conditional parts of an integrable real
shift. They are finite and recover its actual signed conditional mean;
no output balance or conditional-moment contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexNormalization_signed_parts
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (d : Ω → ℝ) (hi : Integrable d P) :
    letI : MeasurableSpace Ω := mΩ
    let dp := fun ω => max (d ω) 0
    let dn := fun ω => max (-d ω) 0
    let cp := sourceSignedConditionalCandidate P B hB dp hi.pos_part
    let cn := sourceSignedConditionalCandidate P B hB dn hi.neg.pos_part
    (0 ≤ᵐ[P] cp) ∧ (0 ≤ᵐ[P] cn) ∧
      (sourceSignedConditionalCandidate P B hB d hi =ᵐ[P] fun ω => cp ω-cn ω) := by
  letI : MeasurableSpace Ω := mΩ
  dsimp only
  have hs := sourceSignedCandidate_sub P B hB _ _ hi.pos_part hi.neg.pos_part
  have he : d =ᵐ[P] fun ω => max (d ω) 0-max (-d ω) 0 :=
    Eventually.of_forall fun ω => (max_zero_sub_max_neg_zero_eq_self (d ω)).symm
  exact ⟨sourceSignedCandidate_nonneg P B hB _ hi.pos_part (Eventually.of_forall fun _ => le_max_right _ _),
    sourceSignedCandidate_nonneg P B hB _ hi.neg.pos_part (Eventually.of_forall fun _ => le_max_right _ _),
    (sourceSignedCandidate_congr_ae P B hB _ _ hi (hi.pos_part.sub hi.neg.pos_part) he).trans hs⟩

end ProSto.Conditioning
