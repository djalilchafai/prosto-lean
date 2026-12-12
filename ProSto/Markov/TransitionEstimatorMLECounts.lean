import Mathlib

/-! Finite observed transition counts for the maximum-likelihood assertion
at ch-markov.tex:2866–2876. Complete each unvisited row by the point mass at
that row's state. This does not silently identify an all-zero empirical row
with a probability distribution. -/
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace ProSto.Markov

variable {E : Type*} [DecidableEq E]

def transitionMLERowIndices (η : ℕ → E) (n : ℕ) (x : E) : Finset ℕ :=
  (Finset.range n).filter (fun k => η k = x)

def transitionMLERowCount (η : ℕ → E) (n : ℕ) (x : E) : ℕ :=
  (transitionMLERowIndices η n x).card

def transitionMLEPairCount (η : ℕ → E) (n : ℕ) (x y : E) : ℕ :=
  ((transitionMLERowIndices η n x).filter (fun k => η (k+1) = y)).card

def transitionMLECompletedKernel (η : ℕ → E) (n : ℕ) (x y : E) : ℝ≥0∞ :=
  if transitionMLERowCount η n x = 0 then (if y = x then 1 else 0)
  else (transitionMLEPairCount η n x y : ℝ≥0∞) / (transitionMLERowCount η n x : ℝ≥0∞)

theorem transitionMLEPairCount_le_row (η : ℕ → E) (n : ℕ) (x y : E) :
    transitionMLEPairCount η n x y ≤ transitionMLERowCount η n x :=
  Finset.card_filter_le _ _

theorem transitionMLEPairCount_pos_observed (η : ℕ → E) {n k : ℕ} (hk : k < n) :
    0 < transitionMLEPairCount η n (η k) (η (k+1)) := by
  apply Finset.card_pos.mpr
  exact ⟨k, by simp [transitionMLERowIndices, hk]⟩

theorem transitionMLERowCount_pos_observed (η : ℕ → E) {n k : ℕ} (hk : k < n) :
    0 < transitionMLERowCount η n (η k) :=
  lt_of_lt_of_le (transitionMLEPairCount_pos_observed η hk)
    (transitionMLEPairCount_le_row η n (η k) (η (k+1)))

theorem transitionMLEPairCount_tsum [Countable E] (η : ℕ → E) (n : ℕ) (x : E) :
    (∑' y, (transitionMLEPairCount η n x y : ℝ≥0∞)) = transitionMLERowCount η n x := by
  have hcount (y : E) : (transitionMLEPairCount η n x y : ℝ≥0∞) =
      ∑ k ∈ transitionMLERowIndices η n x, if η (k+1) = y then 1 else 0 := by
    rw [transitionMLEPairCount, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    split_ifs <;> norm_num
  simp_rw [hcount]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  simp [transitionMLERowCount]

theorem transitionMLECompletedKernel_row_sum [Countable E] (η : ℕ → E) (n : ℕ) (x : E) :
    (∑' y, transitionMLECompletedKernel η n x y) = 1 := by
  by_cases hz : transitionMLERowCount η n x = 0
  · simp [transitionMLECompletedKernel, hz]
  · simp only [transitionMLECompletedKernel, hz, ite_false]
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, transitionMLEPairCount_tsum]
    rw [← div_eq_mul_inv]
    exact ENNReal.div_self (by exact_mod_cast hz) (by simp)

theorem transitionMLECompletedKernel_unvisited (η : ℕ → E) (n : ℕ) (x : E)
    (hz : transitionMLERowCount η n x = 0) (y : E) :
    transitionMLECompletedKernel η n x y = if y = x then 1 else 0 := by
  simp [transitionMLECompletedKernel, hz]

end ProSto.Markov
