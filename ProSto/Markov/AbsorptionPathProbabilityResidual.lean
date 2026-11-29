import ProSto.Markov.AbsorptionFiniteResidualExpansion
import ProSto.Markov.AbsorptionFirstStepMixture

/-!
# The path-space probability in the finite-residual expansion

Source: `ch-markov.tex`, theorem `abs` (i), proof lines 1267–1280. The
finite-substitution module states its recurrence algebraically. Here the
countable-state Ionescu–Tulcea path law identifies that recurrence with the
actual probability of hitting `F` by time `n`, so the source decomposition is
obtained for path-space probabilities.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- The source's finite-substitution identity with the finite-horizon term
written as the actual path-space probability of `{T_F ≤ n}`. The event is
`pathHitSet n F = {ω | ∃ k ≤ n, ω k ∈ F}`. -/
theorem homogeneousMarkovPathMeasure_hitProbability_add_residual_eq_solution
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (a : E → ℝ≥0∞)
    (haF : ∀ x ∈ F, a x = 1)
    (haStep : ∀ x, x ∉ F → a x = ∑' y, K x y * a y) :
    ∀ n x,
      homogeneousMarkovPathMeasure K hrow x (pathHitSet n F) +
        finiteHittingResidual K F a n x = a x := by
  intro n x
  rw [homogeneousMarkovPathMeasure_hitEvent_eq_finiteHittingRecurrence
    K hrow F hF x n]
  exact finiteHittingRecurrence_add_residual_eq_solution
    K F a haF haStep n x

/-- The source's finite-horizon probability is bounded by any nonnegative
solution of the one-step hitting equation. -/
theorem homogeneousMarkovPathMeasure_hitProbability_le_solution
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (a : E → ℝ≥0∞)
    (haF : ∀ x ∈ F, a x = 1)
    (haStep : ∀ x, x ∉ F → a x = ∑' y, K x y * a y) :
    ∀ n x, homogeneousMarkovPathMeasure K hrow x (pathHitSet n F) ≤ a x := by
  intro n x
  rw [homogeneousMarkovPathMeasure_hitEvent_eq_finiteHittingRecurrence
    K hrow F hF x n]
  exact finiteHittingRecurrence_le_solution_of_residual
    K F a haF haStep n x

end ProSto.Markov
