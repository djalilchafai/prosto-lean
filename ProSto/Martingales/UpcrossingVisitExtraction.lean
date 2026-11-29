import Mathlib

/-!
# Extracting successive upcrossings from recurrent visits

Source: `ch-martingales.tex`, proof of the deterministic convergence criterion
`mondes`, lines 2114–2120. After choosing `a < b` strictly between the liminf
and limsup, the course notes that there are infinitely many visits below `a`
and above `b`, hence arbitrarily many upcrossings.

This file formalizes that last extraction step from the two infinitude
statements. It records ordered finite chains of low/high visit indices. It does
not yet identify the chain count with the recursively defined `N∞` of the
course, or formalize the liminf/limsup selection of rational endpoints.
-/

namespace ProSto.Martingales

/-- There are `k` successive low-then-high visits at or after `start`.
This recursive predicate records the ordered indices behind the course's
phrase “une infinité de montées à travers `[a,b]`” (lines 2118–2120). -/
def HasUpcrossingChain (x : ℕ → ℝ) (a b : ℝ) : ℕ → ℕ → Prop
  | 0, _ => True
  | k + 1, start =>
      ∃ i j : ℕ, start ≤ i ∧ i < j ∧ x i ≤ a ∧ b ≤ x j ∧
        HasUpcrossingChain x a b k (j + 1)

/-- Infinitely many low visits and high visits allow extraction of any finite
number of ordered upcrossings, exactly the combinatorial step used after the
liminf/limsup separation in `mondes` (lines 2117–2120). -/
theorem arbitrarily_many_upcrossings_of_infinite_visits
    (x : ℕ → ℝ) (a b : ℝ) (_hab : a < b)
    (hLow : {n : ℕ | x n < a}.Infinite)
    (hHigh : {n : ℕ | b < x n}.Infinite) :
    ∀ k start : ℕ, HasUpcrossingChain x a b k start := by
  intro k
  induction k with
  | zero =>
      intro start
      simp [HasUpcrossingChain]
  | succ k ih =>
      intro start
      obtain ⟨i, hiLow, hstart⟩ := hLow.exists_gt start
      obtain ⟨j, hjHigh, hij⟩ := hHigh.exists_gt i
      refine ⟨i, j, hstart.le, hij, hiLow.le, hjHigh.le, ?_⟩
      exact ih (j + 1)

end ProSto.Martingales
