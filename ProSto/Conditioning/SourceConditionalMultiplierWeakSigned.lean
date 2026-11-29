import ProSto.Conditioning.SourceConditionalMultiplierSignedPullout
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Signed bounded-multiplier approximation529–532 on the original L1 input
class. Product/output integrability is derived; no extra moment of Z or
conditional-law premise is used. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceSignedCandidate_bounded_multiplier_approximation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ)
    (hX : Integrable X P) (hZ : Measurable[B] Z)
    (hbound : ∃ C : ℝ, ∀ ω, ‖Z ω‖ ≤ C) :
    Integrable (fun ω => X ω*Z ω) P ∧
      Integrable (fun ω => sourceSignedConditionalCandidate P B hB X hX ω*Z ω) P ∧
      (∫ ω, X ω*Z ω ∂P) = ∫ ω, sourceSignedConditionalCandidate P B hB X hX ω*Z ω ∂P := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨C,hC⟩ := hbound
  have hz : MemLp Z ∞ P := MemLp.of_bound (hZ.mono hB le_rfl).aestronglyMeasurable C
    (Eventually.of_forall hC)
  have hi : Integrable (fun ω => X ω*Z ω) P := hX.mul_of_top_left hz
  have hp := sourceSignedCandidate_multiplier_pullout P B hB X Z hZ hX hi
  have hout := sourceSignedCandidate_multiplier_product_integrable P B hB X Z hZ hX hi
  have hm : (fun ω => Z ω*sourceSignedConditionalCandidate P B hB X hX ω) =ᵐ[P]
      fun ω => sourceSignedConditionalCandidate P B hB X hX ω*Z ω :=
    Eventually.of_forall fun ω => mul_comm _ _
  refine ⟨hi,hout.congr hm,?_⟩
  calc
    _ = ∫ ω, sourceSignedConditionalCandidate P B hB (fun ω => X ω*Z ω) hi ω ∂P :=
      (sourceSignedCandidate_integral P B hB _ hi).symm
    _ = ∫ ω, Z ω*sourceSignedConditionalCandidate P B hB X hX ω ∂P := integral_congr_ae hp
    _ = _ := integral_congr_ae hm

end ProSto.Conditioning
