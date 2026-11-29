import ProSto.Conditioning.SourceConditionalHolderMeasurable

/-! Original-space finite-conjugate-exponent conditional Holder on the full
Lp input classes. Measurable versions are constructed and transported back
to the actual source signed candidates; no raw-measurability, kernel, moment
integrability or conditional-inequality contract is a caller premise. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceSignedCandidate_holder
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (p q : ℝ) (hpq : p.HolderConjugate q)
    (hX : MemLp X (ENNReal.ofReal p) μ) (hY : MemLp Y (ENNReal.ofReal q) μ) :
    sourceSignedConditionalCandidate μ B hB (fun ω => |X ω*Y ω|)
      (@sourceHolder_product_integrable Ω mΩ μ X Y p q hpq hX hY).abs ≤ᵐ[μ]
      fun ω => (sourceSignedConditionalCandidate μ B hB (fun ω => |X ω|^p)
        (@sourceHolder_power_integrable Ω mΩ μ X p hpq.pos hX) ω)^(1/p) *
        (sourceSignedConditionalCandidate μ B hB (fun ω => |Y ω|^q)
          (@sourceHolder_power_integrable Ω mΩ μ Y q hpq.symm.pos hY) ω)^(1/q) := by
  letI : MeasurableSpace Ω := mΩ
  let V := hX.aestronglyMeasurable.mk X
  let W := hY.aestronglyMeasurable.mk Y
  have heX : X =ᵐ[μ] V := hX.aestronglyMeasurable.ae_eq_mk
  have heY : Y =ᵐ[μ] W := hY.aestronglyMeasurable.ae_eq_mk
  have hmV : Measurable V := hX.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hmW : Measurable W := hY.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hV : MemLp V (ENNReal.ofReal p) μ := hX.ae_eq heX
  have hW : MemLp W (ENNReal.ofReal q) μ := hY.ae_eq heY
  have hp := sourceSignedCandidate_congr_ae μ B hB (fun ω => |X ω*Y ω|) (fun ω => |V ω*W ω|)
    (sourceHolder_product_integrable μ X Y p q hpq hX hY).abs
    (sourceHolder_product_integrable μ V W p q hpq hV hW).abs
    (by filter_upwards [heX,heY] with ω hx hy; rw [hx,hy])
  have hx := sourceSignedCandidate_congr_ae μ B hB (fun ω => |X ω|^p) (fun ω => |V ω|^p)
    (sourceHolder_power_integrable μ X p hpq.pos hX) (sourceHolder_power_integrable μ V p hpq.pos hV)
    (heX.mono fun ω h => congrArg (fun x : ℝ => |x|^p) h)
  have hy := sourceSignedCandidate_congr_ae μ B hB (fun ω => |Y ω|^q) (fun ω => |W ω|^q)
    (sourceHolder_power_integrable μ Y q hpq.symm.pos hY) (sourceHolder_power_integrable μ W q hpq.symm.pos hW)
    (heY.mono fun ω h => congrArg (fun x : ℝ => |x|^q) h)
  filter_upwards [sourceSignedCandidate_holder_measurable μ B hB V W hmV hmW p q hpq hV hW,
    hp,hx,hy] with ω hh hp hx hy
  rwa [← hp,← hx,← hy] at hh

end ProSto.Conditioning
