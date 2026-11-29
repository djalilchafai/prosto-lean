import ProSto.Conditioning.SourceConditionalGeneralHolderRealNorm
import Mathlib.MeasureTheory.Function.Holder

/-! Genuine Lp input classes give the required product and finite-moment
domains and AE finiteness of the actual conditional norm. None of these
integrability/finiteness conclusions is an extra caller premise. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceGeneralHolder_product_memLp
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (p q r : ℝ≥0∞) (heq : 1/r=1/p+1/q) (hX : MemLp X p P) (hY : MemLp Y q P) :
    MemLp (fun ω => X ω*Y ω) r P := by
  letI : ENNReal.HolderTriple p q r := ⟨by simpa only [one_div] using heq.symm⟩
  exact hX.mul hY

 theorem sourceGeneralHolder_moment_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p≠∞) (hX : MemLp X p P) :
    Integrable (fun ω => |X ω|^p.toReal) P := by
  simpa only [Real.norm_eq_abs] using hX.integrable_norm_rpow (zero_lt_one.trans_le hp).ne' hpt

 theorem sourceConditionalLpNorm_finite
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hX : MemLp X p P) :
    ∀ᵐ ω ∂P, sourceConditionalLpNorm (mΩ:=mΩ) P B hB X hX.aestronglyMeasurable p ω < ∞ := by
  letI : MeasurableSpace Ω := mΩ
  by_cases hpt : p=∞
  · subst p
    rw [sourceConditionalLpNorm_top]
    exact sourceConditionalEssentialNorm_finite P B hB X hX
  · let U := sourceEssentialNormInput P X hX.aestronglyMeasurable
    have hU := sourceEssentialNormInput_measurable P X hX.aestronglyMeasurable
    have hfinite : (∫⁻ ω, (U ω)^p.toReal ∂P) < ∞ := by
      have hh := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (zero_lt_one.trans_le hp).ne' hpt hX.eLpNorm_lt_top
      have he := (sourceEssentialNormInput_ae_eq P X hX.aestronglyMeasurable).mono
        (fun ω h => congrArg (fun u : ℝ≥0∞ => u^p.toReal) h)
      rwa [←lintegral_congr_ae he] at hh
    have hce := (sourcePositiveCandidate_finite_mean P B hB _ (hU.pow_const p.toReal) hfinite).1
    filter_upwards [hce] with ω hc
    change sourcePositiveConditionalLpNorm P B hB U hU p ω < ∞
    rw [sourcePositiveConditionalLpNorm_finite P B hB U hU p hpt]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hc.ne

end ProSto.Conditioning
