import ProSto.Conditioning.SourceSignedConditionalBasicProperties

/-! The affine equality step of conditional Jensen, derived from actual
source signed-candidate linearity and constant preservation. -/
open MeasureTheory Filter
namespace ProSto.Conditioning

theorem sourceSignedCandidate_affine
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : Integrable X μ)
    (a b : ℝ) :
    sourceSignedConditionalCandidate μ B hB (fun ω => a*X ω+b)
      ((hX.const_mul a).add (integrable_const b)) =ᵐ[μ]
      fun ω => a*sourceSignedConditionalCandidate μ B hB X hX ω+b := by
  filter_upwards [sourceSignedCandidate_add μ B hB (fun ω => a*X ω) (fun _ => b)
    (hX.const_mul a) (integrable_const b),sourceSignedCandidate_smul μ B hB X hX a,
    sourceSignedCandidate_const μ B hB b] with ω hsum hmul hc
  exact hsum.trans (by rw [hmul,hc])

end ProSto.Conditioning
