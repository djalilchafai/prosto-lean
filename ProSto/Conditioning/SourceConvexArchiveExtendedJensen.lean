import ProSto.Conditioning.SourceConvexArchiveExtendedConditionalOrder
import ProSto.Conditioning.SourceConditionalJensenAffineEnvelope
import ProSto.Conditioning.SourceConditionalJensenAffineEquality

/-! Conditional Jensen with an actual extended positive output: the convex
input need not have a finite moment. The countable affine supports and the
common full event are derived, not supplied. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexExtended_jensen
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (ψ : ℝ → ℝ) (hψ : ConvexOn ℝ univ ψ) :
    letI : MeasurableSpace Ω := mΩ
    let hV : AEMeasurable (fun ω => ENNReal.ofReal (ψ (X ω))) P :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((continuousOn_univ.mp (hψ.continuousOn isOpen_univ)).measurable.comp_aemeasurable hi.aemeasurable)
    (fun ω => ENNReal.ofReal (ψ (sourceSignedConditionalCandidate P B hB X hi ω))) ≤ᵐ[P]
      sourcePositiveConditionalAECandidate P B hB (fun ω => ENNReal.ofReal (ψ (X ω))) hV := by
  letI : MeasurableSpace Ω := mΩ
  dsimp only
  obtain ⟨a,b,hl,hs⟩ := sourceJensen_countable_affine_envelope ψ hψ
  have hc : Continuous ψ := continuousOn_univ.mp (hψ.continuousOn isOpen_univ)
  have hv : AEMeasurable (fun ω => ENNReal.ofReal (ψ (X ω))) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hc.measurable.comp_aemeasurable hi.aemeasurable)
  have hn (n : ℕ) :
      (fun ω => ENNReal.ofReal (a n*sourceSignedConditionalCandidate P B hB X hi ω+b n)) ≤ᵐ[P]
        sourcePositiveConditionalAECandidate P B hB (fun ω => ENNReal.ofReal (ψ (X ω))) hv := by
    have ho := sourceConvexExtended_signed_positive_order P B hB (fun ω => a n*X ω+b n)
      ((hi.const_mul (a n)).add (integrable_const (b n))) _ hv
      (Eventually.of_forall fun ω => ENNReal.ofReal_le_ofReal (hl n (X ω)))
    filter_upwards [ho,sourceSignedCandidate_affine P B hB X hi (a n) (b n)] with ω ho he
    rwa [he] at ho
  filter_upwards [ae_all_iff.mpr hn] with ω hω
  by_cases ht : sourcePositiveConditionalAECandidate P B hB (fun ω => ENNReal.ofReal (ψ (X ω))) hv ω=∞
  · rw [ht]; exact le_top
  · apply (ENNReal.ofReal_le_iff_le_toReal ht).mpr
    rw [hs]
    exact ciSup_le fun n => (ENNReal.ofReal_le_iff_le_toReal ht).mp (hω n)

end ProSto.Conditioning
