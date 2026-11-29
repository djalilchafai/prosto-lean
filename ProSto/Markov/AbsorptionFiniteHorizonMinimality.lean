import Mathlib

/-!
# Finite substitutions in the minimality proof for hitting probabilities

Source: `ch-markov.tex`, theorem `abs` (i), lines 1267–1280. The source starts
from the one-step equation for the eventual hitting probability (obtained at
lines 1258–1266 from the weak Markov property), then substitutes that equation
repeatedly. The finite-horizon hitting probabilities are kept as an explicit
interface here: identifying them with trajectory events requires the Markov
path law and its weak-Markov decomposition, which are not constructed in this
module.
-/

open scoped ENNReal
open Classical

namespace ProSto.Markov

variable {E : Type*}

/-- The source's finite-horizon recurrence for the probability of hitting `F`
within at most `n` transitions. At horizon zero, the path is already in `F`;
one extra transition conditions on the first state and then uses the previous
horizon. This is the explicit trajectory/weak-Markov interface for the
finite substitutions below. -/
structure FiniteHittingProbability (K : E → E → ℝ≥0∞) (F : Set E) where
  value : ℕ → E → ℝ≥0∞
  atZero : ∀ x, value 0 x = if x ∈ F then 1 else 0
  onTarget : ∀ n x, x ∈ F → value n x = 1
  step : ∀ n x, x ∉ F → value (n + 1) x = ∑' y, K x y * value n y

/-- A nonnegative solution of the hitting equation dominates the probability
of hitting the target before each finite horizon. This is the source's repeated
substitution argument, expressed by induction over the number of substitutions.
The equation on `Fᶜ` is the one-step identity for the eventual hitting
probability established separately in the text. -/
theorem finiteHorizon_hittingProbability_le_solution
    (K : E → E → ℝ≥0∞) (F : Set E)
    (p : FiniteHittingProbability K F) (a : E → ℝ≥0∞)
    (haF : ∀ x ∈ F, a x = 1)
    (haStep : ∀ x, x ∉ F → a x = ∑' y, K x y * a y) :
    ∀ n x, p.value n x ≤ a x := by
  classical
  intro n
  induction n with
  | zero =>
      intro x
      rw [p.atZero x]
      by_cases hx : x ∈ F
      · simp [hx, haF x hx]
      · simp [hx]
  | succ n ih =>
      intro x
      by_cases hx : x ∈ F
      · rw [haF x hx]
        rw [p.onTarget (n + 1) x hx]
      · rw [p.step n x hx, haStep x hx]
        exact ENNReal.tsum_le_tsum fun y =>
          by
            gcongr
            exact ih y

end ProSto.Markov
