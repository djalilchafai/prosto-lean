import Mathlib

/-!
# The diagonal completion of a Metropolis row

Source: `ch-markov.tex`, theorem `mhP`, item (i), lines 3239–3242. The source
works on an at most countable state space and sums over all states other than
`x`. This module represents probability masses in `ENNReal`, uses a countable
sum, and proves the diagonal remainder is nonnegative and the completed row
sums to one. It assumes the off-diagonal Metropolis terms are bounded by the
stochastic proposal row; that bound is the preceding acceptance estimate. This
is the row normalization substep, not the full kernel measurability proof.
-/

open scoped ENNReal

namespace ProSto.Markov

/-- Off-diagonal mass in a row, with the diagonal term omitted. -/
noncomputable def mhOffDiagonalRowSum {α : Type*} [Countable α]
    (P : α → α → ℝ≥0∞) (x : α) : ℝ≥0∞ := by
  classical
  exact ∑' y : α, if y = x then 0 else P x y

/-- The diagonal remainder prescribed in the course, in ENNReal probability
mass notation. -/
noncomputable def mhDiagonalCompletion {α : Type*} [Countable α]
    (P : α → α → ℝ≥0∞) (x : α) : ℝ≥0∞ :=
  1 - mhOffDiagonalRowSum P x

/-- The off-diagonal row together with its diagonal completion. -/
noncomputable def mhCompletedTransition {α : Type*} [Countable α]
    (P : α → α → ℝ≥0∞) (x y : α) : ℝ≥0∞ := by
  classical
  exact if y = x then mhDiagonalCompletion P x else P x y

/-- If each off-diagonal entry is bounded by a stochastic proposal row, the
course's diagonal completion is a probability row: its diagonal remainder is
nonnegative and the full countable row sum equals one. -/
theorem mh_diagonal_completion_stochastic_row
    {α : Type*} [Countable α]
    (R P : α → α → ℝ≥0∞)
    (hR : ∀ x, (∑' y : α, R x y) = 1)
    (hP : ∀ x y, y ≠ x → P x y ≤ R x y)
    (x : α) :
    0 ≤ mhDiagonalCompletion P x ∧
      mhDiagonalCompletion P x ≤ 1 ∧
      (∑' y : α, mhCompletedTransition P x y) = 1 := by
  classical
  have hOff_le : mhOffDiagonalRowSum P x ≤ 1 := by
    unfold mhOffDiagonalRowSum
    calc
      (∑' y : α, if y = x then 0 else P x y) ≤ ∑' y : α, R x y :=
        ENNReal.tsum_le_tsum fun y => by
          by_cases hy : y = x
          · simp [hy]
          · simpa [hy] using hP x y hy
      _ = 1 := hR x
  have hdiag_nonneg : 0 ≤ mhDiagonalCompletion P x := bot_le
  have hdiag_le : mhDiagonalCompletion P x ≤ 1 := by
    exact tsub_le_self
  refine ⟨hdiag_nonneg, hdiag_le, ?_⟩
  calc
    (∑' y : α, mhCompletedTransition P x y) =
        mhCompletedTransition P x x +
          ∑' y : α, if y = x then 0 else mhCompletedTransition P x y :=
      ENNReal.tsum_eq_add_tsum_ite (f := fun y => mhCompletedTransition P x y) x
    _ = mhDiagonalCompletion P x + mhOffDiagonalRowSum P x := by
      congr 1
      · simp [mhCompletedTransition]
      · apply tsum_congr
        intro y
        by_cases hy : y = x <;> simp [mhCompletedTransition, hy]
    _ = 1 := tsub_add_cancel_of_le hOff_le

end ProSto.Markov
