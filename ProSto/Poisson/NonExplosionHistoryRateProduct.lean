import ProSto.Poisson.NonExplosionConditionalHistoryAssembly

/-!
# The source rate product is constant on a finite embedded-history fiber

Source: `ch-poisson.tex:1519–1525`. Once the history is the actual vector
`(Z₀,…,Zₙ)`, the product on the right of the conditional Laplace identity is
constant on each exact-history fiber. This module derives that `hConst`
contract from the source rate function and the fiber definition. It does not
derive the conditional laws or independence of the holding times.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Poisson

/-- The event that the first `n+1` embedded-chain states equal a fixed history. -/
def nonExplosionHistoryFiber {Ω S : Type*} {n : ℕ}
    (Z : Fin (n + 1) → Ω → S) (z : Fin (n + 1) → S) : Set Ω :=
  {ω | ∀ k, Z k ω = z k}

/-- The source's finite product, evaluated along the actual embedded chain. -/
noncomputable def nonExplosionPathRateProduct {Ω S : Type*}
    (θ : ℝ) (rate : S → ℝ) {n : ℕ}
    (Z : Fin (n + 1) → Ω → S) : Ω → ℝ :=
  fun ω => ∏ k : Fin (n + 1), (1 + θ / rate (Z k ω))⁻¹

/-- The same product evaluated at a fixed finite history. -/
noncomputable def nonExplosionFixedHistoryRateProduct {S : Type*}
    (θ : ℝ) (rate : S → ℝ) {n : ℕ}
    (z : Fin (n + 1) → S) : ℝ :=
  ∏ k : Fin (n + 1), (1 + θ / rate (z k))⁻¹

/-- On the fiber specifying `(Z₀,…,Zₙ)=z`, the pathwise source rate product
equals its value at that history. This supplies the `hConst` input of the
conditional-history assembly without assuming constancy separately. -/
theorem nonExplosionPathRateProduct_eq_on_historyFiber
    {Ω S : Type*} {n : ℕ} (θ : ℝ) (rate : S → ℝ)
    (Z : Fin (n + 1) → Ω → S) (z : Fin (n + 1) → S)
    {ω : Ω} (hω : ω ∈ nonExplosionHistoryFiber Z z) :
    nonExplosionPathRateProduct θ rate Z ω =
      nonExplosionFixedHistoryRateProduct θ rate z := by
  simp only [nonExplosionPathRateProduct, nonExplosionFixedHistoryRateProduct,
    nonExplosionHistoryFiber, Set.mem_ofPred_eq] at hω ⊢
  apply Finset.prod_congr rfl
  intro k hk
  rw [hω k]

/-- The pathwise product is history-measurable in the sense required by the
source-facing conditional expectation theorem: its value is explicitly given
by the finite history index. -/
theorem nonExplosionPathRateProduct_hConst
    {Ω S : Type*} {n : ℕ} (θ : ℝ) (rate : S → ℝ)
    (Z : Fin (n + 1) → Ω → S) :
    ∀ z ω, ω ∈ nonExplosionHistoryFiber Z z →
      nonExplosionPathRateProduct θ rate Z ω =
        nonExplosionFixedHistoryRateProduct θ rate z := by
  intro z ω hω
  exact nonExplosionPathRateProduct_eq_on_historyFiber θ rate Z z hω

end ProSto.Poisson
