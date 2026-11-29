import ProSto.Conditioning.SourceConditionalGeneralHolderDomains
import ProSto.Conditioning.SourceConditionalIntegrablePositiveVersions

/-! Finite-exponent conditional norm is the actual printed source signed
conditional absolute-moment root. Moment integrability and positive CE signs
are derived from the original Lp membership, not supplied separately. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceConditionalLpNorm_moment_representation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p≠∞) (hX : MemLp X p P) :
    sourceConditionalLpNorm (mΩ:=mΩ) P B hB X hX.aestronglyMeasurable p =ᵐ[P]
      fun ω => ENNReal.ofReal ((sourceSignedConditionalCandidate P B hB (fun ω => |X ω|^p.toReal)
        (sourceGeneralHolder_moment_integrable (mΩ:=mΩ) P X p hp hpt hX) ω)^(1/p.toReal)) := by
  letI : MeasurableSpace Ω := mΩ
  let U := sourceEssentialNormInput P X hX.aestronglyMeasurable
  have hU := sourceEssentialNormInput_measurable P X hX.aestronglyMeasurable
  let F := fun ω => |X ω|^p.toReal
  have hF : Integrable F P := sourceGeneralHolder_moment_integrable (mΩ:=mΩ) P X p hp hpt hX
  have hFp : 0 ≤ᵐ[P] F := Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have he : (fun ω => (U ω)^p.toReal) =ᵐ[P] sourceIntegrableOfReal P F hF := by
    filter_upwards [sourceEssentialNormInput_ae_eq P X hX.aestronglyMeasurable,
      sourceIntegrableOfReal_ae_eq P F hF] with ω hu hf
    change U ω = _ at hu
    rw [hu,hf]
    change ‖X ω‖ₑ^p.toReal = ENNReal.ofReal (|X ω|^p.toReal)
    rw [Real.enorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
  have hce := (sourcePositiveCandidate_congr_ae P B hB (fun ω => (U ω)^p.toReal)
    (sourceIntegrableOfReal P F hF) (hU.pow_const p.toReal)
    (sourceIntegrableOfReal_measurable P F hF) he).trans
    (sourcePositiveOfIntegrable_ae_eq_ofReal_signed P B hB F hF hFp)
  have hnn := sourceSignedCandidate_nonneg P B hB F hF hFp
  filter_upwards [hce,hnn] with ω hce hnn
  change sourcePositiveConditionalLpNorm P B hB U hU p ω = _
  rw [sourcePositiveConditionalLpNorm_finite P B hB U hU p hpt]
  change (sourcePositiveConditionalCandidate P B hB (fun ω => (U ω)^p.toReal)
    (hU.pow_const p.toReal) ω)^(1/p.toReal) = _
  rw [hce]
  exact ENNReal.ofReal_rpow_of_nonneg hnn (by positivity : 0 ≤ 1/p.toReal)

end ProSto.Conditioning
