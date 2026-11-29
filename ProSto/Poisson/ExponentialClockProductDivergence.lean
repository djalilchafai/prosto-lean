import Mathlib

/-!
# Finite-product estimate for the zero–one clock lemma

Source: the footnote in the proof of `exp-loi-0-1` in `ch-poisson.tex`,
lines 313–316. The text invokes the equivalence between convergence of
`∏ (1 + aₙ)` and `∑ aₙ` for positive terms. This file proves the finite
algebraic estimate used in the divergent direction. It does not prove the
infinite-product equivalence or the probability statement of the lemma.
-/

namespace ProSto.Poisson

/-- For nonnegative terms, each finite product `∏ (1 + aᵢ)` dominates
`1 + ∑ aᵢ`. This is the finite estimate behind the divergent-product
direction cited in the `exp-loi-0-1` footnote. -/
theorem one_add_sum_le_prod_one_add {ι : Type*} [DecidableEq ι]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (s : Finset ι) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      have hs : 0 ≤ ∑ j ∈ s, a j := by
        exact Finset.sum_nonneg fun j hj => ha j
      have hai := ha i
      nlinarith [ih]

end ProSto.Poisson
