import ProSto.Martingales.DoobMaxFirstHitMeasurable
import Mathlib.Probability.Martingale.Basic

/-!
# Conditional terminal domination in Doob's maximal inequality

Source: `ch-martingales.tex`, proof of `doobmaxineq`, item (i),
lines 1540–1544. The source uses the defining conditional inequality of a
submartingale, `X_k ≤ E[X_n | ℱ_k]` for `k≤n`, then multiplies it by the
measurable first-hit indicator. This module derives that inequality directly
from Mathlib's `Submartingale` structure and records its indicator-weighted
form. It does not take expectations or prove the maximal inequality.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The conditional terminal domination `X_k ≤ E[X_n | ℱ_k]` follows from
the defining inequality of a submartingale whenever `k≤n`. -/
theorem submartingale_le_condExp_later
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (k n : ℕ) (hkn : k ≤ n) :
    (fun ω => X k ω) ≤ᵐ[μ] μ[X n | ℱ k] :=
  hX.2.1 k n hkn

/-- Multiplying the submartingale conditional inequality by the indicator of
the first-hit event preserves its order, giving the middle inequality in the
displayed `doobmaxineq` calculation. -/
theorem submartingale_first_hit_conditional_product
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (r : ℝ) (k n : ℕ) (hkn : k ≤ n) :
    (fun ω => X k ω *
      Set.indicator (doobFirstHitAt X r k) (fun _ => (1 : ℝ)) ω) ≤ᵐ[μ]
    (fun ω => μ[X n | ℱ k] ω *
      Set.indicator (doobFirstHitAt X r k) (fun _ => (1 : ℝ)) ω) := by
  have hcond := submartingale_le_condExp_later μ ℱ X hX k n hkn
  filter_upwards [hcond] with ω hω
  by_cases hhit : ω ∈ doobFirstHitAt X r k
  · simpa [Set.indicator_apply, hhit] using
      (mul_le_mul_of_nonneg_right hω (by norm_num : 0 ≤ (1 : ℝ)))
  · simp [hhit]

end ProSto.Martingales
