import ProSto.Conditioning.SourceConditionalHolderEndpointPositive
import ProSto.Conditioning.SourceConditionalEssentialNorm
import ProSto.Conditioning.SourceConditionalIntegrablePositiveVersions
import ProSto.Conditioning.SourceSignedConditionalNormBounds
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Source conditional Holder at exponents (1,infinity), using the actual
conditional essential norm rather than a global bound. The integrability of
the product and the AE finiteness of that norm are derived from L1/L-infinity.
All variables live on the original arbitrary probability/subtribu. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceSignedCandidate_holder_one_top
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (hX : Integrable X P) (hY : MemLp Y ∞ P) :
    sourceSignedConditionalCandidate P B hB (fun ω => |X ω*Y ω|)
      (hX.mul_of_top_left hY).abs ≤ᵐ[P]
      fun ω => sourceSignedConditionalCandidate P B hB (fun ω => |X ω|) hX.abs ω *
        (sourceConditionalEssentialNorm (mΩ := mΩ) P B hB Y hY.aestronglyMeasurable ω).toReal := by
  letI : MeasurableSpace Ω := mΩ
  let U := sourceIntegrableOfReal P (fun ω => |X ω|) hX.abs
  let V := sourceEssentialNormInput P Y hY.aestronglyMeasurable
  let F := fun ω => |X ω*Y ω|
  have hF : Integrable F P := (hX.mul_of_top_left hY).abs
  have hmU := sourceIntegrableOfReal_measurable P (fun ω => |X ω|) hX.abs
  have hmV := sourceEssentialNormInput_measurable P Y hY.aestronglyMeasurable
  have heU := sourceIntegrableOfReal_ae_eq P (fun ω => |X ω|) hX.abs
  have heV := sourceEssentialNormInput_ae_eq P Y hY.aestronglyMeasurable
  have heProd : (fun ω => U ω*V ω) =ᵐ[P] sourceIntegrableOfReal P F hF := by
    filter_upwards [heU,heV,sourceIntegrableOfReal_ae_eq P F hF] with ω hu hv hf
    change U ω = _ at hu
    change V ω = _ at hv
    change U ω*V ω = _
    rw [hu,hv,hf]
    change ENNReal.ofReal |X ω| * ‖Y ω‖ₑ = ENNReal.ofReal |X ω*Y ω|
    simp only [Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_mul (abs_nonneg _),← abs_mul]
  have heCE := (sourcePositiveCandidate_congr_ae P B hB _ _ (hmU.mul hmV)
    (sourceIntegrableOfReal_measurable P F hF) heProd).trans
    (sourcePositiveOfIntegrable_ae_eq_ofReal_signed P B hB F hF
      (Eventually.of_forall fun ω => abs_nonneg _))
  have hxCE := sourcePositiveOfIntegrable_ae_eq_ofReal_signed P B hB (fun ω => |X ω|) hX.abs
    (Eventually.of_forall fun ω => abs_nonneg _)
  have hxNN := sourceSignedCandidate_nonneg P B hB (fun ω => |X ω|) hX.abs
    (Eventually.of_forall fun ω => abs_nonneg _)
  have hfNN := sourceSignedCandidate_nonneg P B hB F hF
    (Eventually.of_forall fun ω => abs_nonneg _)
  filter_upwards [sourcePositiveCandidate_holder_one_top P B hB U V hmU hmV,
    heCE,hxCE,hxNN,hfNN,sourceConditionalEssentialNorm_finite P B hB Y hY]
    with ω hh he hx hn hfn hfinite
  change sourcePositiveConditionalCandidate P B hB (fun ω => U ω*V ω) (hmU.mul hmV) ω = _ at he
  change sourcePositiveConditionalCandidate P B hB U hmU ω = _ at hx
  rw [he,hx] at hh
  have ht := ENNReal.toReal_mono (by exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite.ne) hh
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hn,ENNReal.toReal_ofReal hfn, sourceConditionalEssentialNorm, V, F] using ht

 theorem sourceSignedCandidate_holder_one_top_abs
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (hX : Integrable X P) (hY : MemLp Y ∞ P) :
    (fun ω => |sourceSignedConditionalCandidate P B hB (fun ω => X ω*Y ω)
      (hX.mul_of_top_left hY) ω|) ≤ᵐ[P]
      fun ω => sourceSignedConditionalCandidate P B hB (fun ω => |X ω|) hX.abs ω *
        (sourceConditionalEssentialNorm (mΩ := mΩ) P B hB Y hY.aestronglyMeasurable ω).toReal := by
  letI : MeasurableSpace Ω := mΩ
  exact (sourceSignedCandidate_abs_le P B hB _ (hX.mul_of_top_left hY)).trans
    (sourceSignedCandidate_holder_one_top P B hB X Y hX hY)

end ProSto.Conditioning
