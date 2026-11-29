import Mathlib

/-!
# Adaptedness of the discrete stochastic transform

Source: `ch-martingales.tex`, Lemma `marpon`, item (i), and the definition
preceding it at lines 330–340; item (i) is at lines 348–351. We encode
`(H · X)_0 = 0` and, for `n ≥ 1`, the finite sum
`∑_{k=1}^n H_k (X_k - X_{k-1})`. Each summand is measurable at time `n`
because `H` and `X` are adapted and the filtration is increasing; a finite
sum preserves measurability. No integrability, predictability, or martingale
assumption is needed for this item.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The discrete transform from the course. The interval `Icc 1 n` is empty
when `n = 0`, so this definition gives `(H · X)_0 = 0` and the stated sum for
positive `n`. -/
def discreteTransform {Ω : Type*} (H X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, H k ω * (X k ω - X (k - 1) ω)

/-- Adapted integrands and adapted processes have an adapted discrete
transform, as asserted in item (i) of `marpon`. -/
theorem discreteTransform_adapted
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ)
    (H X : ℕ → Ω → ℝ)
    (hH : Adapted ℱ H)
    (hX : Adapted ℱ X) :
    Adapted ℱ (fun n ω => discreteTransform H X n ω) := by
  intro n
  unfold discreteTransform
  apply Finset.measurable_fun_sum
  intro k hk
  rcases Finset.mem_Icc.mp hk with ⟨hk_lower, hk_upper⟩
  have hHk : Measurable[ℱ n] (H k) := hH.measurable_le hk_upper
  have hXk : Measurable[ℱ n] (X k) := hX.measurable_le hk_upper
  have hXprev : Measurable[ℱ n] (X (k - 1)) :=
    hX.measurable_le (Nat.le_trans (Nat.sub_le _ _) hk_upper)
  exact hHk.mul (hXk.sub hXprev)

end ProSto.Martingales
