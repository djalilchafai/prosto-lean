import ProSto.Conditioning.SourceConditionalJensenAffineEnvelope
import ProSto.Conditioning.SourceConditionalJensenAffineEquality

/-! Conditional Jensen for the ACTUAL source signed construction, following
ch-conditionnement.tex480–505: affine equality, minorant monotonicity,
countable common full event, then supremum. No desired envelope or Jensen
contract is supplied by callers. -/
open MeasureTheory Filter
namespace ProSto.Conditioning

 theorem sourceSignedCandidate_jensen
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) (hX : Integrable X μ)
    (hφX : Integrable (fun ω => φ (X ω)) μ) :
    (fun ω => φ (sourceSignedConditionalCandidate μ B hB X hX ω)) ≤ᵐ[μ]
      sourceSignedConditionalCandidate μ B hB (fun ω => φ (X ω)) hφX := by
  obtain ⟨a,b,hle,hsup⟩ := sourceJensen_countable_affine_envelope φ hφ
  have hbound (n : ℕ) : (fun ω => a n*sourceSignedConditionalCandidate μ B hB X hX ω+b n) ≤ᵐ[μ]
      sourceSignedConditionalCandidate μ B hB (fun ω => φ (X ω)) hφX := by
    have hm := sourceSignedCandidate_mono μ B hB (fun ω => a n*X ω+b n)
      (fun ω => φ (X ω)) ((hX.const_mul (a n)).add (integrable_const (b n))) hφX
      (Eventually.of_forall fun ω => hle n (X ω))
    filter_upwards [hm,sourceSignedCandidate_affine μ B hB X hX (a n) (b n)] with ω hm he
    rwa [he] at hm
  have hcommon := ae_all_iff.mpr hbound
  filter_upwards [hcommon] with ω hω
  rw [hsup]
  exact ciSup_le hω

end ProSto.Conditioning
