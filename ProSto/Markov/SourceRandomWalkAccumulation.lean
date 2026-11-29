import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.GroupTheory.Perm.Basic

/-! The additive and right-multiplicative random walk recursions in
`ch-markov.tex`, lines 166–171. -/

namespace ProSto.Markov

/-- The integer walk is its initial position plus the first n increments.
Index k in the sum corresponds to the innovation at time k+1. -/
theorem integer_walk_position {Ω : Type*} (X ε : ℕ → Ω → ℤ)
    (step : ∀ n ω, X (n + 1) ω = X n ω + ε (n + 1) ω) (n : ℕ) (ω : Ω) :
    X n ω = X 0 ω + ∑ k ∈ Finset.range n, ε (k + 1) ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [step, ih, Finset.sum_range_succ, add_assoc]

/-- Multiplying a permutation on the right at each step appends the next
innovation to the ordered product. -/
theorem symmetric_group_right_walk_position {Ω : Type*} {d : ℕ}
    (X ε : ℕ → Ω → Equiv.Perm (Fin d))
    (step : ∀ n ω, X (n + 1) ω = X n ω * ε (n + 1) ω) (n : ℕ) (ω : Ω) :
    X n ω = X 0 ω * ((List.range n).map fun k => ε (k + 1) ω).prod := by
  induction n with
  | zero => simp
  | succ n ih => rw [step, ih, List.range_succ]; simp [mul_assoc]

end ProSto.Markov
