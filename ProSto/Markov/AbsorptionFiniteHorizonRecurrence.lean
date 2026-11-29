import ProSto.Markov.AbsorptionFiniteHorizonMinimality

/-!
# The finite-horizon hitting recurrence used in the minimality proof

Source: `ch-markov.tex`, theorem `abs` (i), proof lines 1271–1280. Repeated
substitution starts with the probability of hitting the target within a finite
horizon and conditions on the first transition. This file constructs the
resulting recurrence from a nonnegative kernel and applies the finite
minimality argument already formalized in
`AbsorptionFiniteHorizonMinimality.lean`.

The project does not yet provide a Markov-chain path-space measure whose
cylinder probabilities are identified with the trajectory events. Therefore
the recursive values below are not asserted to equal
`Pˣ(T_F ≤ n)`; that source-facing probability identification remains an
explicit interface gap.
-/

open scoped ENNReal
open Classical

namespace ProSto.Markov

variable {E : Type*}

/-- The source's finite-horizon recursion, with the target absorbing once it
has been hit. For a point outside the target, one conditions on the first
transition and continues with one fewer step. -/
noncomputable def finiteHittingRecurrence
    (K : E → E → ℝ≥0∞) (F : Set E) : ℕ → E → ℝ≥0∞
  | 0, x => if x ∈ F then 1 else 0
  | n + 1, x => if x ∈ F then 1 else ∑' y, K x y * finiteHittingRecurrence K F n y

theorem finiteHittingRecurrence_atZero
    (K : E → E → ℝ≥0∞) (F : Set E) (x : E) :
    finiteHittingRecurrence K F 0 x = if x ∈ F then 1 else 0 := rfl

theorem finiteHittingRecurrence_onTarget
    (K : E → E → ℝ≥0∞) (F : Set E) :
    ∀ n x, x ∈ F → finiteHittingRecurrence K F n x = 1 := by
  intro n
  induction n with
  | zero => intro x hx; simp [finiteHittingRecurrence, hx]
  | succ n ih => intro x hx; simp [finiteHittingRecurrence, hx]

theorem finiteHittingRecurrence_step
    (K : E → E → ℝ≥0∞) (F : Set E) (n : ℕ) (x : E) (hx : x ∉ F) :
    finiteHittingRecurrence K F (n + 1) x =
      ∑' y, K x y * finiteHittingRecurrence K F n y := by
  simp [finiteHittingRecurrence, hx]

/-- A stochastic transition kernel keeps the recursively defined
finite-horizon hitting values within the probability interval `[0,1]`. -/
theorem finiteHittingRecurrence_le_one
    (K : E → E → ℝ≥0∞) (F : Set E)
    (hKrow : ∀ x, ∑' y, K x y = 1) :
    ∀ n x, finiteHittingRecurrence K F n x ≤ 1 := by
  intro n
  induction n with
  | zero =>
      intro x
      by_cases hx : x ∈ F <;> simp [finiteHittingRecurrence, hx]
  | succ n ih =>
      intro x
      by_cases hx : x ∈ F
      · simp [finiteHittingRecurrence, hx]
      · rw [finiteHittingRecurrence_step K F n x hx]
        calc
          (∑' y, K x y * finiteHittingRecurrence K F n y) ≤
              ∑' y, K x y * 1 :=
            ENNReal.tsum_le_tsum fun y => by
              exact mul_le_mul_of_nonneg_left (ih y) (by positivity)
          _ = 1 := by simpa using hKrow x

/-- A concrete witness for the finite-horizon recurrence interface. It is a
kernel-recursion object; identifying it with an actual Markov-chain hitting
probability requires the path-law interface described in the module header. -/
noncomputable def finiteHittingProbabilityOfKernel
    (K : E → E → ℝ≥0∞) (F : Set E) : FiniteHittingProbability K F where
  value := finiteHittingRecurrence K F
  atZero := finiteHittingRecurrence_atZero K F
  onTarget := finiteHittingRecurrence_onTarget K F
  step := finiteHittingRecurrence_step K F

/-- The source's repeated-substitution bound for the concrete finite-horizon
recurrence. The competing solution equation remains the separate hypothesis
established for the eventual hitting probability in the text. -/
theorem finiteHittingRecurrence_le_solution
    (K : E → E → ℝ≥0∞) (F : Set E) (a : E → ℝ≥0∞)
    (haF : ∀ x ∈ F, a x = 1)
    (haStep : ∀ x, x ∉ F → a x = ∑' y, K x y * a y) :
    ∀ n x, finiteHittingRecurrence K F n x ≤ a x := by
  exact finiteHorizon_hittingProbability_le_solution K F
    (finiteHittingProbabilityOfKernel K F) a haF haStep

end ProSto.Markov
