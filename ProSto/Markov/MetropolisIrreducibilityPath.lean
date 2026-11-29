import ProSto.Markov.MetropolisSkeleton

/-!
# Transfer of positive transition paths for Metropolis–Hastings

Source: `ch-markov.tex`, proof of `mhP`, item (iii), lines 3256–3259.
The text says irreducibility is inherited because the two kernels have the
same off-diagonal skeleton. This file formalizes the corresponding path
argument: every finite positive-transition path for the proposal gives one
for the Metropolis kernel. The path relation is stated directly; its
identification with positivity of a matrix power is not part of this module.
-/

namespace ProSto.Markov

variable {α : Type*} [Countable α] [DecidableEq α]

/-- A finite path whose every transition has positive weight. The empty path
is included so that path concatenation can be expressed recursively. -/
inductive PositiveTransitionPath (K : α → α → ℝ) : α → α → Prop where
  | refl (x : α) : PositiveTransitionPath K x x
  | step {x y z : α} (hxy : 0 < K x y)
      (hyz : PositiveTransitionPath K y z) : PositiveTransitionPath K x z

/-- The diagonal holding probability of the Metropolis kernel is at least
the proposal's diagonal probability, as in the aperiodicity sentence of the
source proof. -/
private theorem metropolis_diagonal_positive_of_proposal
    (μ : α → ℝ) (R : α → α → ℝ)
    (hμ : ∀ x, 0 < μ x)
    (hR_nonneg : ∀ x y, 0 ≤ R x y)
    (hR_row_sum : ∀ x, ∑' y, R x y = 1)
    {x : α} (hxx : 0 < R x x) :
    0 < mhHastingsEntry μ R x x := by
  exact lt_of_lt_of_le hxx
    (metropolis_diagonal_ge_proposal μ R hμ hR_nonneg hR_row_sum x)

/-- Each positive proposal transition is a positive Metropolis transition.
Off the diagonal this is the skeleton identity; on the diagonal it follows
from the holding-probability bound in the source proof. -/
private theorem metropolis_positive_of_proposal
    (μ : α → ℝ) (R : α → α → ℝ)
    (hμ : ∀ x, 0 < μ x)
    (hR_nonneg : ∀ x y, 0 ≤ R x y)
    (hR_row_sum : ∀ x, ∑' y, R x y = 1)
    (hR_support : ∀ x y, R x y = 0 ↔ R y x = 0)
    {x y : α} (hxy : 0 < R x y) :
    0 < mhHastingsEntry μ R x y := by
  by_cases hEq : x = y
  · subst y
    exact metropolis_diagonal_positive_of_proposal μ R hμ hR_nonneg
      hR_row_sum hxy
  · have h := (metropolis_off_diagonal_support_iff μ R hμ hR_nonneg
      hR_support x y hEq).2 hxy
    exact h

/-- A finite path with positive proposal transitions transfers to a finite
path with positive Metropolis transitions. This is the pathwise content of
the source's assertion that the off-diagonal skeleton is preserved. -/
theorem metropolis_path_of_proposal_path
    (μ : α → ℝ) (R : α → α → ℝ)
    (hμ : ∀ x, 0 < μ x)
    (hR_nonneg : ∀ x y, 0 ≤ R x y)
    (hR_row_sum : ∀ x, ∑' y, R x y = 1)
    (hR_support : ∀ x y, R x y = 0 ↔ R y x = 0)
    {x y : α} (hpath : PositiveTransitionPath R x y) :
    PositiveTransitionPath (mhHastingsEntry μ R) x y := by
  induction hpath with
  | refl x => exact .refl x
  | step hxy _ ih =>
      exact .step
        (metropolis_positive_of_proposal μ R hμ hR_nonneg hR_row_sum
          hR_support hxy) ih

end ProSto.Markov
