import ProSto.Conditioning.SourceSignedConditionalBasicProperties
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Actual L1 conditional absolute-value bound and contraction used at the
last source DCT step (ch-conditionnement.tex474–477). No norm bound or output
contract is assumed, and the input variables need only be integrable. -/
open MeasureTheory Filter
open scoped ENNReal
namespace ProSto.Conditioning

theorem sourceSignedCandidate_abs_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (f : Ω → ℝ) (hf : Integrable f μ) :
    (fun ω => |sourceSignedConditionalCandidate μ B hB f hf ω|) ≤ᵐ[μ]
      sourceSignedConditionalCandidate μ B hB (fun ω => |f ω|) hf.abs := by
  filter_upwards [sourceSignedCandidate_ae_eq_condExp μ B hB f hf,
    sourceSignedCandidate_ae_eq_condExp μ B hB (fun ω => |f ω|) hf.abs,
    abs_condExp_ae_le_condExp_abs (μ := μ) (m := B) f] with ω hf ha hb
  rwa [hf,ha]

theorem sourceSignedCandidate_sub
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (f g : Ω → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    sourceSignedConditionalCandidate μ B hB (fun ω => f ω-g ω) (hf.sub hg) =ᵐ[μ]
      fun ω => sourceSignedConditionalCandidate μ B hB f hf ω-
        sourceSignedConditionalCandidate μ B hB g hg ω := by
  have hh := sourceSignedCandidate_linear_combination μ B hB f g hf hg 1 (-1)
  have hc := sourceSignedCandidate_congr_ae μ B hB (fun ω => f ω-g ω)
    (fun ω => (1 : ℝ)*f ω+(-1 : ℝ)*g ω) (hf.sub hg)
    ((hf.const_mul 1).add (hg.const_mul (-1))) (Eventually.of_forall fun ω => by ring)
  exact hc.trans (hh.mono fun ω h => by simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using h)

theorem sourceSignedCandidate_abs_sub_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (f g : Ω → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (fun ω => |sourceSignedConditionalCandidate μ B hB f hf ω-
      sourceSignedConditionalCandidate μ B hB g hg ω|) ≤ᵐ[μ]
      sourceSignedConditionalCandidate μ B hB (fun ω => |f ω-g ω|) (hf.sub hg).abs := by
  filter_upwards [sourceSignedCandidate_sub (mΩ := mΩ) μ B hB f g hf hg,
    sourceSignedCandidate_abs_le (mΩ := mΩ) μ B hB (fun ω => f ω-g ω) (hf.sub hg)] with ω hs ha
  rwa [hs] at ha

theorem sourceSignedCandidate_integral_abs_sub_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (f g : Ω → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ ω, |sourceSignedConditionalCandidate μ B hB f hf ω-
      sourceSignedConditionalCandidate μ B hB g hg ω| ∂μ) ≤ ∫ ω, |f ω-g ω| ∂μ := by
  have hi := (sourceSignedCandidate_properties μ B hB f hf).2.1
  have hj := (sourceSignedCandidate_properties μ B hB g hg).2.1
  have hk := (sourceSignedCandidate_properties μ B hB (fun ω => |f ω-g ω|) (hf.sub hg).abs).2.1
  calc
    _ ≤ ∫ ω, sourceSignedConditionalCandidate μ B hB (fun ω => |f ω-g ω|) (hf.sub hg).abs ω ∂μ :=
      integral_mono_ae (hi.sub hj).abs hk (sourceSignedCandidate_abs_sub_le (mΩ := mΩ) μ B hB f g hf hg)
    _ = _ := sourceSignedCandidate_integral μ B hB _ _

theorem sourceSignedCandidate_eLpNorm_one_sub_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (f g : Ω → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    eLpNorm (fun ω => sourceSignedConditionalCandidate μ B hB f hf ω-
      sourceSignedConditionalCandidate μ B hB g hg ω) 1 μ ≤
      eLpNorm (fun ω => f ω-g ω) 1 μ := by
  have hi := (sourceSignedCandidate_properties μ B hB f hf).2.1
  have hj := (sourceSignedCandidate_properties μ B hB g hg).2.1
  change eLpNorm (sourceSignedConditionalCandidate μ B hB f hf-sourceSignedConditionalCandidate μ B hB g hg) 1 μ ≤ eLpNorm (f-g) 1 μ
  rw [eLpNorm_one_eq_lintegral_enorm (hi.sub hj).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm (hi.sub hj),
    eLpNorm_one_eq_lintegral_enorm (hf.sub hg).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm (hf.sub hg)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using sourceSignedCandidate_integral_abs_sub_le (mΩ := mΩ) μ B hB f g hf hg

end ProSto.Conditioning
