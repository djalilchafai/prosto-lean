import ProSto.Markov.MetropolisDetailedBalance
import ProSto.Markov.MetropolisAcceptanceBounds

/-!
# Metropolis–Hastings off-diagonal support and diagonal mass

Source: `ch-markov.tex`, proof of `mhP`, item (iii), lines 3256–3259. The
course identifies the off-diagonal support of `P` with that of `R` and uses
`P(x,x) ≥ R(x,x)` for aperiodicity. Here the support equivalence is derived
from the piecewise acceptance rule and symmetric proposal support. The
diagonal bound follows by comparing the off-diagonal row sums and using the
stochastic row identities. This module does not prove the pathwise transfer
of irreducibility.
-/

namespace ProSto.Markov

variable {α : Type*} [Countable α] [DecidableEq α]

set_option linter.unusedSectionVars false in
/-- Off the diagonal, positivity of the accepted transition is equivalent to
positivity of the proposal, when every state has positive target mass and the
proposal has symmetric support. -/
theorem metropolis_off_diagonal_support_iff
    (μ : α → ℝ) (R : α → α → ℝ)
    (hμ : ∀ x, 0 < μ x)
    (hR_nonneg : ∀ x y, 0 ≤ R x y)
    (hR_support : ∀ x y, R x y = 0 ↔ R y x = 0)
    (x y : α) (hxy : x ≠ y) :
    0 < mhHastingsEntry μ R x y ↔ 0 < R x y := by
  have hentry : mhHastingsEntry μ R x y =
      R x y * mhAcceptance (μ x) (μ y) (R x y) (R y x) := by
    simp [mhHastingsEntry, hxy]
  rw [hentry]
  constructor
  · intro hP
    by_contra hR
    have hRzero : R x y = 0 := by
      apply le_antisymm _ (hR_nonneg x y)
      exact le_of_not_gt hR
    simp [mhAcceptance, hRzero] at hP
  · intro hRxy
    have hRyx : 0 < R y x := by
      have hne : R y x ≠ 0 := by
        intro hz
        have := (hR_support x y).mpr hz
        linarith
      exact lt_of_le_of_ne (hR_nonneg y x) (Ne.symm hne)
    have hratio : 0 < μ y * R y x / (μ x * R x y) := by
      apply div_pos
      · exact mul_pos (hμ y) hRyx
      · exact mul_pos (hμ x) hRxy
    have hAlpha : 0 < mhAcceptance (μ x) (μ y) (R x y) (R y x) := by
      simp only [mhAcceptance, hRxy]
      exact lt_min (by norm_num) hratio
    exact mul_pos hRxy hAlpha

set_option linter.unusedSectionVars false in
/-- The accepted off-diagonal row sum is no larger than the proposal
off-diagonal row sum, using `0≤α≤1` pointwise. -/
private theorem mhOffDiagonalEntry_le_proposal
    (μ : α → ℝ) (R : α → α → ℝ)
    (hμ : ∀ x, 0 < μ x)
    (hR_nonneg : ∀ x y, 0 ≤ R x y)
    (x y : α) :
    0 ≤ mhOffDiagonalEntry μ R x y ∧
      mhOffDiagonalEntry μ R x y ≤ if y = x then 0 else R x y := by
  by_cases hyx : y = x
  · simp [mhOffDiagonalEntry, hyx]
  · have hAlpha := metropolisAcceptance_bounds
      (μ x) (μ y) (R x y) (R y x) (hμ x) (hμ y).le
      (hR_nonneg x y) (hR_nonneg y x)
    have hAlpha' : 0 ≤ mhAcceptance (μ x) (μ y) (R x y) (R y x) ∧
        mhAcceptance (μ x) (μ y) (R x y) (R y x) ≤ 1 := by
      simpa [mhAcceptance, metropolisAcceptance] using hAlpha
    have hentry : mhOffDiagonalEntry μ R x y =
        R x y * mhAcceptance (μ x) (μ y) (R x y) (R y x) := by
      simp [mhOffDiagonalEntry, Ne.symm hyx]
    constructor
    · rw [hentry]
      exact mul_nonneg (hR_nonneg x y) hAlpha'.1
    · rw [hentry]
      simpa [hyx] using
        (mul_le_of_le_one_right (hR_nonneg x y) hAlpha'.2)

/-- If the proposal row sums to one and its real-valued row is summable, then
the holding probability defined in `mhHastingsEntry` is at least `R(x,x)`.
This is the diagonal inequality used by the source for aperiodicity. -/
theorem metropolis_diagonal_ge_proposal
    (μ : α → ℝ) (R : α → α → ℝ)
    (hμ : ∀ x, 0 < μ x)
    (hR_nonneg : ∀ x y, 0 ≤ R x y)
    (hR_row_sum : ∀ x, ∑' y, R x y = 1)
    (x : α) :
    R x x ≤ mhHastingsEntry μ R x x := by
  have hR_summable : ∀ x, Summable (R x) := by
    intro x
    by_contra hnot
    have hzero := tsum_eq_zero_of_not_summable hnot
    have hrow := hR_row_sum x
    rw [hzero] at hrow
    norm_num at hrow
  let p : α → ℝ := mhOffDiagonalEntry μ R x
  let r : α → ℝ := fun y => if y = x then 0 else R x y
  have hp_nonneg : ∀ y, 0 ≤ p y := fun y =>
    (mhOffDiagonalEntry_le_proposal μ R hμ hR_nonneg x y).1
  have hpr : ∀ y, p y ≤ r y := by
    intro y
    exact (mhOffDiagonalEntry_le_proposal μ R hμ hR_nonneg x y).2
  have hr_nonneg : ∀ y, 0 ≤ r y := by
    intro y
    by_cases hy : y = x
    · simp [r, hy]
    · simp [r, hy, hR_nonneg x y]
  have hr_summable : Summable r :=
    Summable.of_nonneg_of_le hr_nonneg (fun y => by
      by_cases hy : y = x
      · change (if y = x then 0 else R x y) ≤ R x y
        simp [hy, hR_nonneg x x]
      · simp [r, hy]) (hR_summable x)
  have hp_summable : Summable p :=
    Summable.of_nonneg_of_le hp_nonneg hpr hr_summable
  have hsum_le : ∑' y, p y ≤ ∑' y, r y :=
    Summable.tsum_le_tsum hpr hp_summable hr_summable
  have hrow_split := (hR_summable x).tsum_eq_add_tsum_ite x
  have hrow : 1 = R x x + ∑' y, r y := by
    calc
      1 = ∑' y, R x y := (hR_row_sum x).symm
      _ = R x x + ∑' y, if y = x then 0 else R x y := hrow_split
      _ = R x x + ∑' y, r y := by rfl
  have hPdiag : mhHastingsEntry μ R x x = 1 - ∑' y, p y := by
    simp [mhHastingsEntry, p, mhOffDiagonalEntry]
  rw [hPdiag]
  linarith

end ProSto.Markov
