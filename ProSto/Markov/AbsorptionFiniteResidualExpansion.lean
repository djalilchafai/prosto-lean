import ProSto.Markov.AbsorptionFiniteHorizonRecurrence

/-!
# Explicit residual in the finite-substitution proof for hitting probabilities

Source: `ch-markov.tex:1267–1280`. The course expands a competing harmonic
solution into the probability of hitting by time `n` plus a nonnegative
remainder over paths that stay outside `F` for `n` steps. This module defines
that remainder recursively and proves the exact decomposition.
-/

open scoped ENNReal
open Classical

namespace ProSto.Markov

variable {E : Type*}

/-- The source residual `εₙ`: start with `a(x)` outside `F`, then at each
substitution take one transition that remains outside `F`. -/
noncomputable def finiteHittingResidual
    (K : E → E → ℝ≥0∞) (F : Set E) (a : E → ℝ≥0∞) : ℕ → E → ℝ≥0∞
  | 0, x => if x ∈ F then 0 else a x
  | n + 1, x =>
      if x ∈ F then 0 else
        ∑' y, if y ∈ F then 0 else K x y * finiteHittingResidual K F a n y

/-- The source remainder is nonnegative at every horizon. -/
theorem finiteHittingResidual_nonneg
    (K : E → E → ℝ≥0∞) (F : Set E) (a : E → ℝ≥0∞) :
    ∀ n x, 0 ≤ finiteHittingResidual K F a n x := by
  intro n x
  exact bot_le

/-- The source remainder vanishes when the starting state is already in `F`. -/
theorem finiteHittingResidual_onTarget
    (K : E → E → ℝ≥0∞) (F : Set E) (a : E → ℝ≥0∞) :
    ∀ n x, x ∈ F → finiteHittingResidual K F a n x = 0 := by
  intro n
  induction n with
  | zero => intro x hx; simp [finiteHittingResidual, hx]
  | succ n ih => intro x hx; simp [finiteHittingResidual, hx]

/-- Literal finite-substitution decomposition from the text: for every `n`,
the competing solution is the finite-horizon hitting probability plus the
nonnegative mass of paths that have stayed outside `F` for `n` transitions. -/
theorem finiteHittingRecurrence_add_residual_eq_solution
    (K : E → E → ℝ≥0∞) (F : Set E) (a : E → ℝ≥0∞)
    (haF : ∀ x ∈ F, a x = 1)
    (haStep : ∀ x, x ∉ F → a x = ∑' y, K x y * a y) :
    ∀ n x,
      finiteHittingRecurrence K F n x + finiteHittingResidual K F a n x = a x := by
  intro n
  induction n with
  | zero =>
      intro x
      by_cases hx : x ∈ F
      · simp [finiteHittingRecurrence, finiteHittingResidual, hx, haF x hx]
      · simp [finiteHittingRecurrence, finiteHittingResidual, hx]
  | succ n ih =>
      intro x
      by_cases hx : x ∈ F
      · rw [finiteHittingRecurrence_onTarget K F (n + 1) x hx,
          finiteHittingResidual_onTarget K F a (n + 1) x hx]
        simp [haF x hx]
      · rw [finiteHittingRecurrence_step K F n x hx]
        simp only [finiteHittingResidual, hx, ↓reduceIte]
        rw [← ENNReal.tsum_add]
        calc
          (∑' y, (K x y * finiteHittingRecurrence K F n y +
              if y ∈ F then 0 else K x y * finiteHittingResidual K F a n y)) =
              ∑' y, K x y * a y := by
            apply tsum_congr
            intro y
            by_cases hy : y ∈ F
            · simp [hy, finiteHittingRecurrence_onTarget K F n y hy, haF y hy]
            · simp only [hy, ↓reduceIte]
              rw [← mul_add, ih y]
          _ = a x := (haStep x hx).symm

/-- The minimality inequality follows from the source's explicit
finite-horizon probability plus nonnegative residual decomposition. -/
theorem finiteHittingRecurrence_le_solution_of_residual
    (K : E → E → ℝ≥0∞) (F : Set E) (a : E → ℝ≥0∞)
    (haF : ∀ x ∈ F, a x = 1)
    (haStep : ∀ x, x ∉ F → a x = ∑' y, K x y * a y) :
    ∀ n x, finiteHittingRecurrence K F n x ≤ a x := by
  intro n x
  rw [← finiteHittingRecurrence_add_residual_eq_solution K F a haF haStep n x]
  exact le_add_right le_rfl

end ProSto.Markov
