import ProSto.Conditioning.SourceConvexSignedExtendedArithmetic
import ProSto.Conditioning.SourceConvexArchiveNormalizationSourceCompanion
import ProSto.Conditioning.SourceConvexArchiveExtendedNegativePart

/-! Literal positive-part minus finite negative-part expectation convention.
The convex-L1 applications derive the negative-part input; no totalized
Bochner expectation of a nonintegrable convex image is used. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def sourceSignedExtendedExpectation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) : EReal :=
  (∫⁻ ω, ENNReal.ofReal (max (Y ω) 0) ∂P).toEReal-
    ((∫ ω,max (-Y ω) 0 ∂P) : ℝ)

def sourceSignedExtendedConditionalExpectation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (Y : Ω → ℝ) (hy : AEMeasurable Y P)
    (hn : Integrable (fun ω => max (-Y ω) 0) P) : Ω → EReal :=
  letI : MeasurableSpace Ω := mΩ
  fun ω => (sourcePositiveConditionalAECandidate P B hB
    (fun ω => ENNReal.ofReal (max (Y ω) 0))
    (ENNReal.measurable_ofReal.comp_aemeasurable (hy.max aemeasurable_const)) ω).toEReal-
      (sourceSignedConditionalCandidate P B hB (fun ω => max (-Y ω) 0) hn ω : ℝ)

theorem sourceSignedExtendedConditional_remainder_shift
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (Y R : Ω → ℝ)
    (hy : AEMeasurable Y P) (hr : AEMeasurable R P) (hpr : 0 ≤ᵐ[P] R)
    (hn : Integrable (fun ω => max (-Y ω) 0) P)
    (hd : Integrable (fun ω => max (Y ω) 0-R ω) P) :
    letI : MeasurableSpace Ω := mΩ
    sourceSignedExtendedConditionalExpectation P B hB Y hy hn =ᵐ[P]
      fun ω => (sourcePositiveConditionalAECandidate P B hB
        (fun ω => ENNReal.ofReal (R ω))
        (ENNReal.measurable_ofReal.comp_aemeasurable hr) ω).toEReal+
        ((sourceSignedConditionalCandidate P B hB (fun ω => max (Y ω) 0-R ω) hd ω-
          sourceSignedConditionalCandidate P B hB (fun ω => max (-Y ω) 0) hn ω : ℝ) : EReal) := by
  letI : MeasurableSpace Ω := mΩ
  have hb := sourceConvexNormalization_conditional_balance P B hB (fun ω => max (Y ω) 0) R
    (hy.max aemeasurable_const) hr (Eventually.of_forall fun _ => le_max_right _ _) hpr hd
  filter_upwards [hb] with ω hb
  rcases hb with ⟨hp,hnn,hparts,hadd⟩
  have he := sourceConvexSignedExtended_balance _ _ _ _ hp hnn hadd
  change _=_ at he
  unfold sourceSignedExtendedConditionalExpectation
  rw [he,add_sub_assoc,←EReal.coe_sub,←hparts]

end ProSto.Conditioning
