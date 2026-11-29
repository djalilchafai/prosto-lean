import ProSto.Conditioning.SourceConditionalHolder
import ProSto.Conditioning.SourceSignedConditionalNormBounds

/-! Signed-product and zero-moment consequences of finite conditional Holder.
All original Lp moment/product integrability is derived; no conditional
inequality or regular-kernel contract is a premise. Endpoint exponents1/∞
remain separate from the finite conjugate domain in this packet. -/
open MeasureTheory Filter
open scoped ENNReal
namespace ProSto.Conditioning

 theorem sourceSignedCandidate_holder_abs
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (p q : ℝ) (hpq : p.HolderConjugate q)
    (hX : MemLp X (ENNReal.ofReal p) μ) (hY : MemLp Y (ENNReal.ofReal q) μ) :
    (fun ω => |sourceSignedConditionalCandidate μ B hB (fun ω => X ω*Y ω)
      (@sourceHolder_product_integrable Ω mΩ μ X Y p q hpq hX hY) ω|) ≤ᵐ[μ]
      fun ω => (sourceSignedConditionalCandidate μ B hB (fun ω => |X ω|^p)
        (@sourceHolder_power_integrable Ω mΩ μ X p hpq.pos hX) ω)^(1/p) *
        (sourceSignedConditionalCandidate μ B hB (fun ω => |Y ω|^q)
          (@sourceHolder_power_integrable Ω mΩ μ Y q hpq.symm.pos hY) ω)^(1/q) := by
  letI : MeasurableSpace Ω := mΩ
  exact (sourceSignedCandidate_abs_le μ B hB _ (sourceHolder_product_integrable μ X Y p q hpq hX hY)).trans
    (sourceSignedCandidate_holder μ B hB X Y p q hpq hX hY)

 theorem sourceSignedCandidate_holder_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (p q : ℝ) (hpq : p.HolderConjugate q)
    (hX : MemLp X (ENNReal.ofReal p) μ) (hY : MemLp Y (ENNReal.ofReal q) μ) :
    ∀ᵐ ω ∂μ, (sourceSignedConditionalCandidate μ B hB (fun ω => |X ω|^p)
      (@sourceHolder_power_integrable Ω mΩ μ X p hpq.pos hX) ω=0 ∨
      sourceSignedConditionalCandidate μ B hB (fun ω => |Y ω|^q)
        (@sourceHolder_power_integrable Ω mΩ μ Y q hpq.symm.pos hY) ω=0) →
      sourceSignedConditionalCandidate μ B hB (fun ω => X ω*Y ω)
        (@sourceHolder_product_integrable Ω mΩ μ X Y p q hpq hX hY) ω=0 ∧
      sourceSignedConditionalCandidate μ B hB (fun ω => |X ω*Y ω|)
        (@sourceHolder_product_integrable Ω mΩ μ X Y p q hpq hX hY).abs ω=0 := by
  letI : MeasurableSpace Ω := mΩ
  have hi := sourceHolder_product_integrable μ X Y p q hpq hX hY
  filter_upwards [sourceSignedCandidate_holder μ B hB X Y p q hpq hX hY,
    sourceSignedCandidate_abs_le μ B hB (fun ω => X ω*Y ω) hi,
    sourceSignedCandidate_nonneg μ B hB (fun ω => |X ω*Y ω|) hi.abs
      (Eventually.of_forall fun ω => abs_nonneg _)] with ω hh habs hn
  intro hz
  have he : sourceSignedConditionalCandidate μ B hB (fun ω => |X ω*Y ω|) hi.abs ω=0 := by
    rcases hz with hz|hz
    · rw [hz,Real.zero_rpow hpq.one_div_ne_zero,zero_mul] at hh
      exact le_antisymm hh hn
    · rw [hz,Real.zero_rpow hpq.symm.one_div_ne_zero,mul_zero] at hh
      exact le_antisymm hh hn
  refine ⟨?_,he⟩
  apply abs_eq_zero.mp
  exact le_antisymm (habs.trans_eq he) (abs_nonneg _)

end ProSto.Conditioning
