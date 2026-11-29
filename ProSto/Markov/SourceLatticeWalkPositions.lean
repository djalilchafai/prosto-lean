import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Measure.Basic

/-! The recursion and finite sum for the simple walk on ℤᵈ in
`ch-markov.tex`, lines 436–438. -/

open MeasureTheory

namespace ProSto.Markov

/-- A path on the integer lattice satisfies the one-step update precisely
when every position is its starting point plus the increments indexed 1 to n. -/
theorem lattice_walk_recursion_iff_prefix_sum {d : ℕ}
    (X ε : ℕ → Fin d → ℤ) :
    (∀ n, X (n + 1) = X n + ε (n + 1)) ↔
    (∀ n, X n = X 0 + ∑ j ∈ Finset.range n, ε (j + 1)) := by
  constructor
  · intro h n
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih, Finset.sum_range_succ, add_assoc]
  · intro h n
    calc
      X (n + 1) = X 0 + ∑ j ∈ Finset.range (n + 1), ε (j + 1) := h _
      _ = (X 0 + ∑ j ∈ Finset.range n, ε (j + 1)) + ε (n + 1) := by
        rw [Finset.sum_range_succ, add_assoc]
      _ = X n + ε (n + 1) := by rw [← h n]

/-- The two equalities in the source display hold simultaneously for all
steps on one full-measure event under the original walk's law. -/
theorem lattice_walk_position_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (X ε : ℕ → Ω → Fin d → ℤ)
    (step : ∀ n, ∀ᵐ ω ∂P, X (n + 1) ω = X n ω + ε (n + 1) ω) :
    ∀ᵐ ω ∂P, ∀ n, X (n + 1) ω = X n ω + ε (n + 1) ω ∧
      X (n + 1) ω = X 0 ω + ∑ j ∈ Finset.range (n + 1), ε (j + 1) ω := by
  filter_upwards [ae_all_iff.mpr step] with ω h
  exact fun n => ⟨h n, (lattice_walk_recursion_iff_prefix_sum (fun k => X k ω)
    (fun k => ε k ω)).mp h (n + 1)⟩

end ProSto.Markov
