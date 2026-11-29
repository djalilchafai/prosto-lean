import ProSto.Markov.MetropolisAcceptanceBalance
import ProSto.Markov.MetropolisZeroProposalBalance

/-!
# Detailed balance for the Metropolis–Hastings entries

Source: `ch-markov.tex`, theorem `mhP`, item (ii), proof lines 3243–3252.
The state space is countable, `μ(x)>0`, and `R` is a nonnegative stochastic
proposal with symmetric support. The off-diagonal proof follows the two cases
in the text: positive proposal flow is the minimum of the two opposing flows;
zero proposal flow vanishes in both directions by support symmetry. The
diagonal equality is reflexive. This proves detailed balance directly from
the source acceptance rule, without invoking a general reversibility theorem.
The row-sum assumption records the source's stochastic-kernel context; this
module does not prove that the newly defined `P` itself is stochastic.
-/

namespace ProSto.Markov

variable {α : Type*} [Countable α] [DecidableEq α]

/-- The off-diagonal Metropolis–Hastings entry; the diagonal is set to zero
here so it can be summed to define the holding probability. -/
noncomputable def mhOffDiagonalEntry
    (μ : α → ℝ) (R : α → α → ℝ) (x y : α) : ℝ :=
  if x = y then 0 else R x y * mhAcceptance (μ x) (μ y) (R x y) (R y x)

/-- The transition entry with the source's holding probability on the
diagonal and the Metropolis acceptance rule off the diagonal. -/
noncomputable def mhHastingsEntry
    (μ : α → ℝ) (R : α → α → ℝ) (x y : α) : ℝ :=
  if x = y then 1 - ∑' z, mhOffDiagonalEntry μ R x z
  else R x y * mhAcceptance (μ x) (μ y) (R x y) (R y x)

set_option linter.unusedSectionVars false in
/-- The full detailed-balance identity for the source's Metropolis–Hastings
entries. `hR_row_sum` states that the proposal is stochastic; it is contextual
to the construction of the kernel, while the algebraic identity uses
nonnegativity and symmetric support. -/
theorem metropolis_hastings_detailed_balance
    (μ : α → ℝ) (R : α → α → ℝ)
    (hμ : ∀ x, 0 < μ x)
    (hR_nonneg : ∀ x y, 0 ≤ R x y)
    (_hR_row_sum : ∀ x, ∑' y, R x y = 1)
    (hR_support : ∀ x y, R x y = 0 ↔ R y x = 0) :
    ∀ x y, μ x * mhHastingsEntry μ R x y =
      μ y * mhHastingsEntry μ R y x := by
  intro x y
  by_cases hxy : x = y
  · subst y
    rfl
  · have hPxy : mhHastingsEntry μ R x y =
        R x y * mhAcceptance (μ x) (μ y) (R x y) (R y x) := by
      simp [mhHastingsEntry, hxy]
    have hPyx : mhHastingsEntry μ R y x =
        R y x * mhAcceptance (μ y) (μ x) (R y x) (R x y) := by
      simp [mhHastingsEntry, hxy, eq_comm]
    by_cases hRxy : 0 < R x y
    · have hRyx : 0 < R y x := by
        have hRyx_ne : R y x ≠ 0 := by
          intro hzero
          have hxzero := (hR_support x y).mpr hzero
          linarith
        exact lt_of_le_of_ne (hR_nonneg y x) (Ne.symm hRyx_ne)
      rw [hPxy, hPyx]
      simp only [mhAcceptance, hRxy, hRyx]
      calc
        μ x * (R x y * min 1 (μ y * R y x / (μ x * R x y))) =
            min (μ x * R x y) (μ y * R y x) :=
          metropolis_off_diagonal_flow (μ x) (μ y) (R x y) (R y x)
            (hμ x) (hμ y) hRxy hRyx
        _ = min (μ y * R y x) (μ x * R x y) := min_comm _ _
        _ = μ y * (R y x * min 1 (μ x * R x y / (μ y * R y x))) :=
          (metropolis_off_diagonal_flow (μ y) (μ x) (R y x) (R x y)
            (hμ y) (hμ x) hRyx hRxy).symm
    · have hRxy_zero : R x y = 0 := by
        apply le_antisymm _ (hR_nonneg x y)
        exact le_of_not_gt hRxy
      rw [hPxy, hPyx]
      exact metropolis_zero_proposal_flow_balance
        (μ x) (μ y) (R x y) (R y x) (hμ x) (hμ y)
        (hR_nonneg x y) (hR_nonneg y x) (hR_support x y) hRxy_zero

end ProSto.Markov
