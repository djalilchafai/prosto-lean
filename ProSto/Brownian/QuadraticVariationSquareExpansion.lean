import Mathlib

/-!
# Finite expansion of the square of the Brownian quadratic-variation sum

Source: `ch-brownien.tex`, proof of `bmvar`, item (i), lines 530–536. The
first displayed calculation expands the square of the finite sum of squared
increments into diagonal fourth powers and twice the cross terms `i < j`.
This module proves that finite algebraic identity pointwise. It does not
establish the Brownian moment identities or take expectations.
-/

namespace ProSto.Brownian

private theorem sum_range_square_expand (a : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, a i) ^ 2 =
      (∑ i ∈ Finset.range n, (a i) ^ 2) +
        2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hsum : (∑ i ∈ Finset.range (n + 1), a i) =
          (∑ i ∈ Finset.range n, a i) + a n := Finset.sum_range_succ a n
      have hdiag : (∑ i ∈ Finset.range (n + 1), (a i) ^ 2) =
          (∑ i ∈ Finset.range n, (a i) ^ 2) + (a n) ^ 2 :=
        Finset.sum_range_succ (fun i => (a i) ^ 2) n
      have hcross :
          (∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range j, a i * a j) =
            (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i * a j) +
              ∑ i ∈ Finset.range n, a i * a n := by
        rw [Finset.sum_range_succ]
      have hquad :
          ((∑ i ∈ Finset.range n, a i) + a n) ^ 2 =
            (∑ i ∈ Finset.range n, a i) ^ 2 +
              2 * (∑ i ∈ Finset.range n, a i) * a n + (a n) ^ 2 := by ring
      have hcrossLast : (∑ i ∈ Finset.range n, a i * a n) =
          (∑ i ∈ Finset.range n, a i) * a n := by
        rw [Finset.sum_mul]
      rw [hsum, hdiag, hcross, hcrossLast, hquad, ih]
      ring

/-- For any finite list of increments, the square of the sum of their
squared absolute values expands into the sum of fourth powers plus twice the
cross terms with earlier index `i < j`, exactly the first algebraic step in
the second-moment calculation for `r₂`. -/
theorem quadratic_variation_sum_square_expansion
    {Ω : Type*} (increment : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (∑ i ∈ Finset.range n, |increment i ω| ^ 2) ^ 2 =
      (∑ i ∈ Finset.range n, |increment i ω| ^ 4) +
        2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
          |increment i ω| ^ 2 * |increment j ω| ^ 2 := by
  have h := sum_range_square_expand (fun i => |increment i ω| ^ 2) n
  have hfour (x : ℝ) : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
  calc
    (∑ i ∈ Finset.range n, |increment i ω| ^ 2) ^ 2 =
        (∑ i ∈ Finset.range n, |increment i ω| ^ 2) ^ 2 := rfl
    _ = (∑ i ∈ Finset.range n, (|increment i ω| ^ 2) ^ 2) +
        2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
          |increment i ω| ^ 2 * |increment j ω| ^ 2 := h
    _ = (∑ i ∈ Finset.range n, |increment i ω| ^ 4) +
        2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
          |increment i ω| ^ 2 * |increment j ω| ^ 2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact (hfour (increment i ω)).symm

end ProSto.Brownian
