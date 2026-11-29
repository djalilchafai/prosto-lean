import ProSto.Markov.AbsorptionFiniteHorizonRecurrence

/-!
# Finite-horizon recurrence for mean hitting times

Source: `ch-markov.tex:1238–1280`, item (ii). The source says that the
minimality argument for the mean hitting time is established in the same way
as for hitting probabilities. This module makes those finite substitutions
explicit: start at zero, assign zero on the target, and add one transition
step plus the transition-row average at each horizon.

The separate identification of this recurrence limit with the expectation of
the path-space hitting time remains a bridge to prove.
-/

open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*}

/-- Finite-horizon recurrence intended to represent the expected hitting time
truncated at that horizon; the path-space expectation identification is kept
as a separate open bridge. -/
noncomputable def finiteMeanHittingRecurrence
    (K : E → E → ℝ≥0∞) (F : Set E) : ℕ → E → ℝ≥0∞ := by
  classical
  intro n
  induction n with
  | zero => exact fun _ => 0
  | succ n ih =>
      exact fun x => if x ∈ F then 0 else
        1 + ∑' y, K x y * ih y

/-- At horizon zero, the truncated mean hitting time is zero. -/
theorem finiteMeanHittingRecurrence_atZero
    (K : E → E → ℝ≥0∞) (F : Set E) (x : E) :
    finiteMeanHittingRecurrence K F 0 x = 0 := rfl

/-- Once the chain starts in `F`, all finite-horizon hitting times are zero. -/
theorem finiteMeanHittingRecurrence_onTarget
    (K : E → E → ℝ≥0∞) (F : Set E) :
    ∀ n x, x ∈ F → finiteMeanHittingRecurrence K F n x = 0 := by
  classical
  intro n
  induction n with
  | zero => intro x hx; rfl
  | succ n ih => intro x hx; simp [finiteMeanHittingRecurrence, hx]

/-- The finite-horizon first-step equation off the target. -/
theorem finiteMeanHittingRecurrence_step
    (K : E → E → ℝ≥0∞) (F : Set E) (n : ℕ) (x : E) (hx : x ∉ F) :
    finiteMeanHittingRecurrence K F (n + 1) x =
      1 + ∑' y, K x y * finiteMeanHittingRecurrence K F n y := by
  classical
  simp [finiteMeanHittingRecurrence, hx]

/-- Repeated finite-horizon substitutions bound every truncated mean by any
nonnegative solution of the source boundary-value system. -/
theorem finiteMeanHittingRecurrence_le_solution
    (K : E → E → ℝ≥0∞) (F : Set E) (m : E → ℝ≥0∞)
    (hmF : ∀ x ∈ F, m x = 0)
    (hmStep : ∀ x, x ∉ F →
      m x = 1 + ∑' y, K x y * m y) :
    ∀ n x, finiteMeanHittingRecurrence K F n x ≤ m x := by
  classical
  intro n
  induction n with
  | zero => intro x; simp [finiteMeanHittingRecurrence]
  | succ n ih =>
      intro x
      by_cases hx : x ∈ F
      · simp [finiteMeanHittingRecurrence, hx, hmF x hx]
      · rw [finiteMeanHittingRecurrence_step K F n x hx, hmStep x hx]
        have hsum :
            (∑' y, K x y * finiteMeanHittingRecurrence K F n y) ≤
              ∑' y, K x y * m y :=
          ENNReal.tsum_le_tsum fun y =>
            mul_le_mul_of_nonneg_left (ih y) (by positivity)
        simpa [add_comm] using add_le_add_left hsum (1 : ℝ≥0∞)

end ProSto.Markov
