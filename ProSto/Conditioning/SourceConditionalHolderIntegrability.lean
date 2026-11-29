import ProSto.Conditioning.SourceSignedConditionalBasicProperties
import Mathlib.MeasureTheory.Function.Holder

/-! Actual finite-exponent Holder input moments and product integrability.
These are derived from Lp membership; no integrability target is supplied. -/
open MeasureTheory
open scoped ENNReal
namespace ProSto.Conditioning

theorem sourceHolder_product_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    (p q : ℝ) (hpq : p.HolderConjugate q)
    (hX : MemLp X (ENNReal.ofReal p) μ) (hY : MemLp Y (ENNReal.ofReal q) μ) :
    Integrable (fun ω => X ω*Y ω) μ := by
  letI : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
  exact hX.integrable_mul hY

theorem sourceHolder_power_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (p : ℝ) (hp : 0 < p)
    (hX : MemLp X (ENNReal.ofReal p) μ) : Integrable (fun ω => |X ω|^p) μ := by
  simpa only [ENNReal.toReal_ofReal hp.le,Real.norm_eq_abs] using
    hX.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top

end ProSto.Conditioning
