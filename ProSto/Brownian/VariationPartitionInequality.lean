import Mathlib

/-!
# A partition inequality used in the infinite-variation proof

Source: `ch-brownien.tex`, proof of Theorem `bmvar`, item (ii), lines 560–568.
For increments `xᵢ`, the text uses
`∑ |xᵢ| ≥ (∑ |xᵢ|²) / maxᵢ |xᵢ|`.
This module proves the finite-sum algebra behind that inequality, expressing
the maximum by an upper bound `M`. It does not prove the Brownian path limits.
-/

namespace ProSto.Brownian

/-- If every absolute increment is at most `M > 0`, then the sum of absolute
increments dominates the sum of their squares divided by `M`. This is the
algebraic inequality used in the proof of `bmvar` (ii). -/
theorem sum_abs_ge_sum_sq_div_of_bound
    {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℝ) {M : ℝ}
    (hM : 0 < M) (hbound : ∀ i ∈ s, |x i| ≤ M) :
    (s.sum fun i => |x i|) ≥ (s.sum fun i => |x i| ^ 2) / M := by
  rw [ge_iff_le]
  apply (div_le_iff₀ hM).2
  calc
    (s.sum fun i => |x i| ^ 2) ≤ s.sum (fun i => M * |x i|) := by
      apply Finset.sum_le_sum
      intro i hi
      have hxi := hbound i hi
      have habs : 0 ≤ |x i| := abs_nonneg _
      nlinarith [sq_nonneg (|x i| - M)]
    _ = M * (s.sum fun i => |x i|) := by rw [← Finset.mul_sum]
    _ = (s.sum fun i => |x i|) * M := by ring

end ProSto.Brownian
