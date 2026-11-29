import ProSto.Markov.KernelIteratesAndPaths

set_option linter.unusedSectionVars false

/-!
# Addition of positive return times for a countable ENNReal kernel

Source: `ch-markov.tex`, proof of `periode` (iii), lines 2528–2531. We first
prove the Chapman–Kolmogorov formula for the ENNReal iterates defined in
`KernelIteratesAndPaths.lean`; the diagonal term with intermediate state `x`
then proves that positive return times at `x` are closed under addition.

No stochastic row-mass assumption is needed for this implication: ENNReal
entries are nonnegative, and Tonelli's theorem for countable ENNReal sums
provides composition associativity. The theorem is therefore stated for an
arbitrary countable ENNReal kernel; a Markov kernel is a special case.
-/

open scoped ENNReal

namespace ProSto.Markov

variable {α : Type*} [Countable α] [DecidableEq α]

/-- Associativity of the countable ENNReal composition used to define kernel
powers. The proof expands both sides as a double sum and exchanges its order. -/
theorem countableKernelComp_assoc
    (A B C : α → α → ℝ≥0∞) (x y : α) :
    countableKernelComp (countableKernelComp A B) C x y =
      countableKernelComp A (countableKernelComp B C) x y := by
  unfold countableKernelComp
  calc
    (∑' z, (∑' w, A x w * B w z) * C z y) =
        ∑' z, ∑' w, A x w * B w z * C z y := by
      apply tsum_congr
      intro z
      rw [ENNReal.tsum_mul_right]
    _ = ∑' w, ∑' z, A x w * B w z * C z y := by
      exact ENNReal.tsum_comm
    _ = ∑' w, A x w * ∑' z, B w z * C z y := by
      apply tsum_congr
      intro w
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro z
      simp only [mul_assoc]

/-- The powers from `KernelIteratesAndPaths` satisfy the source's
Chapman–Kolmogorov identity, with a countable sum over the intermediate state. -/
theorem countableKernelPower_add
    (K : α → α → ℝ≥0∞) (m n : ℕ) (x y : α) :
    countableKernelPower K (m + n) x y =
      ∑' z, countableKernelPower K m x z * countableKernelPower K n z y := by
  revert m x y
  induction n with
  | zero =>
      intro m x y
      change countableKernelPower K m x y =
        countableKernelComp (countableKernelPower K m) (countableKernelPower K 0) x y
      unfold countableKernelComp countableKernelPower
      rw [tsum_eq_single y]
      · simp
      · intro z hzy
        simp [hzy]
  | succ n ih =>
      intro m x y
      change countableKernelComp (countableKernelPower K (m + n)) K x y =
        countableKernelComp (countableKernelPower K m)
          (countableKernelComp (countableKernelPower K n) K) x y
      have hkernel : countableKernelPower K (m + n) =
          countableKernelComp (countableKernelPower K m) (countableKernelPower K n) := by
        funext z w
        exact ih m z w
      rw [hkernel]
      exact countableKernelComp_assoc _ _ _ _ _

/-- The diagonal Chapman–Kolmogorov sum is at least its term with intermediate
state `x`, which is the precise inequality used in the return-time proof. -/
theorem countableKernelPower_add_diagonal_lower_bound
    (K : α → α → ℝ≥0∞) (m n : ℕ) (x : α) :
    countableKernelPower K m x x * countableKernelPower K n x x ≤
      countableKernelPower K (m + n) x x := by
  rw [countableKernelPower_add]
  exact ENNReal.le_tsum (f := fun z =>
    countableKernelPower K m x z * countableKernelPower K n z x) x

/-- Positive return times at one state form an additive set, by the source's
Chapman–Kolmogorov diagonal term. -/
def PositiveReturnTime (K : α → α → ℝ≥0∞) (x : α) : Set ℕ :=
  {n | 0 < n ∧ 0 < countableKernelPower K n x x}

theorem positiveReturnTime_add_closed
    (K : α → α → ℝ≥0∞) (x : α) {m n : ℕ}
    (hm : m ∈ PositiveReturnTime K x) (hn : n ∈ PositiveReturnTime K x) :
    m + n ∈ PositiveReturnTime K x := by
  rcases hm with ⟨hmpos, hmreturn⟩
  rcases hn with ⟨hnpos, hnreturn⟩
  refine ⟨by omega, ?_⟩
  have hprod : 0 < countableKernelPower K m x x * countableKernelPower K n x x :=
    ENNReal.mul_pos_iff.mpr ⟨hmreturn, hnreturn⟩
  exact lt_of_lt_of_le hprod (countableKernelPower_add_diagonal_lower_bound K m n x)

end ProSto.Markov
