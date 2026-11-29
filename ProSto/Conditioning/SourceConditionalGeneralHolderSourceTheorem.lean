import ProSto.Conditioning.SourceConditionalGeneralHolderReal
import ProSto.Conditioning.SourceConditionalGeneralHolderDomains

/-! Labelled general-r reading/extension of the conditional Holder exercise
513–514, with rappels134–140 as the explicit exponent convention. The
unrestricted norm inequality is proved for all AE real inputs in the
imported endpoint; this wrapper DERIVES the original Lp product and all
conditional-norm finiteness domains when actual Lp inputs are supplied. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceConditionalHolder_general_r_source_companion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (p q r : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (heq : 1/r=1/p+1/q) (hX : MemLp X p P) (hY : MemLp Y q P) :
    ∃ hXY : MemLp (fun ω => X ω*Y ω) r P,
      (sourceConditionalLpNorm (mΩ:=mΩ) P B hB (fun ω => X ω*Y ω) hXY.aestronglyMeasurable r ≤ᵐ[P]
        fun ω => sourceConditionalLpNorm (mΩ:=mΩ) P B hB X hX.aestronglyMeasurable p ω *
          sourceConditionalLpNorm (mΩ:=mΩ) P B hB Y hY.aestronglyMeasurable q ω) ∧
      (∀ᵐ ω ∂P,
        sourceConditionalLpNorm (mΩ:=mΩ) P B hB (fun ω => X ω*Y ω) hXY.aestronglyMeasurable r ω < ∞ ∧
        sourceConditionalLpNorm (mΩ:=mΩ) P B hB X hX.aestronglyMeasurable p ω < ∞ ∧
        sourceConditionalLpNorm (mΩ:=mΩ) P B hB Y hY.aestronglyMeasurable q ω < ∞) := by
  letI : MeasurableSpace Ω := mΩ
  have hXY := sourceGeneralHolder_product_memLp P X Y p q r heq hX hY
  refine ⟨hXY,sourceConditionalLpNorm_holder P B hB X Y hX.aestronglyMeasurable hY.aestronglyMeasurable
    p q r hp hq hr heq,?_⟩
  filter_upwards [sourceConditionalLpNorm_finite P B hB (fun ω => X ω*Y ω) r hr hXY,
    sourceConditionalLpNorm_finite P B hB X p hp hX,
    sourceConditionalLpNorm_finite P B hB Y q hq hY] with ω hxy hx hy
  exact ⟨hxy,hx,hy⟩

end ProSto.Conditioning
