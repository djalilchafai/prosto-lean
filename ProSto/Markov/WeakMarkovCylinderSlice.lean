import Mathlib

/-!
# Weak-Markov factorization for survival histories

Source: `ch-markov.tex`, Markov-chain definition and chaining formula,
lines 105–127, used in `rec-mux-inv` (ii), lines 1787–1799. This module
derives the factorization of a sum over all surviving finite histories from
the source's cylinder chaining formula.

The project does not yet define a Markov-chain law on `E^ℕ`, conditional laws
given finite histories, or a theorem identifying probabilities of survival
events with sums of cylinder masses. Thus this module is the finite-cylinder
interface step; it does not claim to derive the corresponding measure-level
identity from an existing process API.
-/

open scoped ENNReal

noncomputable section

namespace ProSto.Markov

/-- The mass of a finite trajectory cylinder and its one-step transition
kernel. `chainRule` is the course's finite-cylinder chaining formula after
appending one state. -/
structure FiniteCylinderMarkovLaw (E : Type*) where
  cylinderMass : ∀ n : ℕ, (Fin (n + 1) → E) → ℝ≥0∞
  kernel : E → E → ℝ≥0∞
  chainRule : ∀ (n : ℕ) (h : Fin (n + 1) → E) (y : E),
    cylinderMass (n + 1) (Fin.snoc h y) =
      kernel (h (Fin.last n)) y * cylinderMass n h

/-- A finite history begins at `x` and avoids `x` at all positive times
through its final coordinate. -/
def survivingHistory {E : Type*} (x : E) (n : ℕ) (h : Fin (n + 1) → E) : Prop :=
  h 0 = x ∧ ∀ i : Fin (n + 1), 0 < i.val → h i ≠ x

/-- Finite-cylinder mass of histories that have survived through `n` and end
at `z`. -/
def survivingHistoryMass {E : Type*} (L : FiniteCylinderMarkovLaw E)
    (x z : E) (n : ℕ) : ℝ≥0∞ := by
  classical
  exact ∑' h : (Fin (n + 1) → E),
    if survivingHistory x n h ∧ h (Fin.last n) = z then L.cylinderMass n h else 0

/-- Finite-cylinder mass of histories that survive through `n`, end at `z`,
and make the next transition to `y`. -/
def survivingHistoryJointMass {E : Type*} (L : FiniteCylinderMarkovLaw E)
    (x z y : E) (n : ℕ) : ℝ≥0∞ := by
  classical
  exact ∑' h : (Fin (n + 1) → E),
    if survivingHistory x n h ∧ h (Fin.last n) = z then
      L.cylinderMass (n + 1) (Fin.snoc h y) else 0

/-- Summing the cylinder chain rule over surviving histories gives the weak
Markov factorization on the survival slice. This is the finite-history
calculation underlying the source's `*` step; probability-measure/event
identification remains a separate interface. -/
theorem survivingHistoryJointMass_eq_kernel_mul
    {E : Type*} (L : FiniteCylinderMarkovLaw E) (x z y : E) (n : ℕ) :
    survivingHistoryJointMass L x z y n =
      L.kernel z y * survivingHistoryMass L x z n := by
  classical
  unfold survivingHistoryJointMass survivingHistoryMass
  calc
    (∑' h : (Fin (n + 1) → E),
        if survivingHistory x n h ∧ h (Fin.last n) = z then
          L.cylinderMass (n + 1) (Fin.snoc h y) else 0)
        = ∑' h : (Fin (n + 1) → E),
            if survivingHistory x n h ∧ h (Fin.last n) = z then
              L.kernel (h (Fin.last n)) y * L.cylinderMass n h else 0 := by
              apply tsum_congr
              intro h
              by_cases hh : survivingHistory x n h ∧ h (Fin.last n) = z
              · simp [hh, L.chainRule]
              · simp [hh]
    _ = ∑' h : (Fin (n + 1) → E),
          L.kernel z y *
            (if survivingHistory x n h ∧ h (Fin.last n) = z then
              L.cylinderMass n h else 0) := by
              apply tsum_congr
              intro h
              by_cases hh : survivingHistory x n h ∧ h (Fin.last n) = z
              · simp [hh]
              · simp [hh]
    _ = L.kernel z y * survivingHistoryMass L x z n := ENNReal.tsum_mul_left

end ProSto.Markov
