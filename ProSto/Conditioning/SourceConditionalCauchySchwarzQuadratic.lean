import ProSto.Conditioning.SourceSignedConditionalBasicProperties
import Mathlib.MeasureTheory.Function.L2Space

/-! Quadratic conditional tests for the Cauchy–Schwarz exercise at
ch-conditionnement.tex513–514. Product integrability is derived from L2;
only actual source-candidate linearity and positivity are used. -/
open MeasureTheory Filter
namespace ProSto.Conditioning

theorem sourceSignedCandidate_three_linear_combination
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (f g h : Ω → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (a b c : ℝ) :
    sourceSignedConditionalCandidate μ B hB (fun ω => a*f ω+b*g ω+c*h ω)
      (((hf.const_mul a).add (hg.const_mul b)).add (hh.const_mul c)) =ᵐ[μ]
      fun ω => a*sourceSignedConditionalCandidate μ B hB f hf ω+
        b*sourceSignedConditionalCandidate μ B hB g hg ω+
        c*sourceSignedConditionalCandidate μ B hB h hh ω := by
  letI : MeasurableSpace Ω := mΩ
  filter_upwards [sourceSignedCandidate_add μ B hB (fun ω => a*f ω+b*g ω) (fun ω => c*h ω)
    ((hf.const_mul a).add (hg.const_mul b)) (hh.const_mul c),
    sourceSignedCandidate_linear_combination μ B hB f g hf hg a b,
    sourceSignedCandidate_smul μ B hB h hh c] with ω ha hab hc
  exact ha.trans (by rw [hab,hc])

theorem sourceSignedCandidate_quadratic_form_nonneg
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (t : ℝ) :
    0 ≤ᵐ[μ] fun ω =>
      sourceSignedConditionalCandidate μ B hB (fun ω => (X ω)^2) hX.integrable_sq ω+
      (2*t)*sourceSignedConditionalCandidate μ B hB (fun ω => X ω*Y ω) (hX.integrable_mul hY) ω+
      t^2*sourceSignedConditionalCandidate μ B hB (fun ω => (Y ω)^2) hY.integrable_sq ω := by
  letI : MeasurableSpace Ω := mΩ
  let f : Ω → ℝ := fun ω => 1*(X ω)^2+(2*t)*(X ω*Y ω)+t^2*(Y ω)^2
  have hi : Integrable f μ := ((hX.integrable_sq.const_mul 1).add
    ((hX.integrable_mul hY).const_mul (2*t))).add (hY.integrable_sq.const_mul (t^2))
  have hp : 0 ≤ᵐ[μ] f := Eventually.of_forall fun ω => by
    dsimp [f]
    nlinarith [sq_nonneg (X ω+t*Y ω)]
  filter_upwards [sourceSignedCandidate_nonneg μ B hB f hi hp,
    sourceSignedCandidate_three_linear_combination μ B hB (fun ω => (X ω)^2)
      (fun ω => X ω*Y ω) (fun ω => (Y ω)^2) hX.integrable_sq
      (hX.integrable_mul hY) hY.integrable_sq 1 (2*t) (t^2)] with ω hn he
  change 0 ≤ sourceSignedConditionalCandidate μ B hB f hi ω at hn
  rw [he] at hn
  simpa only [one_mul,Pi.zero_apply] using hn

end ProSto.Conditioning
