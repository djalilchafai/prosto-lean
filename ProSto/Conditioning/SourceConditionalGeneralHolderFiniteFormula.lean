import ProSto.Conditioning.SourceConditionalGeneralHolderSourceTheorem
import ProSto.Conditioning.SourceConditionalGeneralHolderMomentRepresentation

/-! The printed finite moment-root formula for the general-r interpretation.
All three actual source signed conditional moments are well-defined because
Lp input/product/moment integrability is DERIVED; no moment, sign or desired
conditional inequality is supplied as a premise. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceConditionalHolder_general_finite_moment_formula
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (p q r : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpt : p≠∞) (hqt : q≠∞) (hrt : r≠∞)
    (heq : 1/r=1/p+1/q) (hX : MemLp X p P) (hY : MemLp Y q P) :
    letI : MeasurableSpace Ω := mΩ
    let hXY := sourceGeneralHolder_product_memLp (mΩ:=mΩ) P X Y p q r heq hX hY
    (fun ω => (sourceSignedConditionalCandidate P B hB (fun ω => |X ω*Y ω|^r.toReal)
      (sourceGeneralHolder_moment_integrable (mΩ:=mΩ) P _ r hr hrt hXY) ω)^(1/r.toReal)) ≤ᵐ[P]
      fun ω => (sourceSignedConditionalCandidate P B hB (fun ω => |X ω|^p.toReal)
        (sourceGeneralHolder_moment_integrable (mΩ:=mΩ) P X p hp hpt hX) ω)^(1/p.toReal) *
        (sourceSignedConditionalCandidate P B hB (fun ω => |Y ω|^q.toReal)
          (sourceGeneralHolder_moment_integrable (mΩ:=mΩ) P Y q hq hqt hY) ω)^(1/q.toReal) := by
  letI : MeasurableSpace Ω := mΩ
  have hXY := sourceGeneralHolder_product_memLp P X Y p q r heq hX hY
  have hMR := sourceGeneralHolder_moment_integrable P (fun ω => X ω*Y ω) r hr hrt hXY
  have hMP := sourceGeneralHolder_moment_integrable P X p hp hpt hX
  have hMQ := sourceGeneralHolder_moment_integrable P Y q hq hqt hY
  have hnR := sourceSignedCandidate_nonneg P B hB (fun ω => |X ω*Y ω|^r.toReal) hMR
    (Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) _)
  have hnP := sourceSignedCandidate_nonneg P B hB (fun ω => |X ω|^p.toReal) hMP
    (Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) _)
  have hnQ := sourceSignedCandidate_nonneg P B hB (fun ω => |Y ω|^q.toReal) hMQ
    (Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) _)
  have hnorm := sourceConditionalLpNorm_holder P B hB X Y hX.aestronglyMeasurable hY.aestronglyMeasurable
    p q r hp hq hr heq
  have hrRep := sourceConditionalLpNorm_moment_representation P B hB (fun ω => X ω*Y ω) r hr hrt hXY
  have hpRep := sourceConditionalLpNorm_moment_representation P B hB X p hp hpt hX
  have hqRep := sourceConditionalLpNorm_moment_representation P B hB Y q hq hqt hY
  filter_upwards [hnorm,hrRep,hpRep,hqRep,hnR,hnP,hnQ] with ω hh hrr hpp hqq hnr hnp hnq
  rw [hrr,hpp,hqq] at hh
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hh
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hnr _),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnp _),ENNReal.toReal_ofReal (Real.rpow_nonneg hnq _)] using ht

end ProSto.Conditioning
