import Mathlib

/-!
# Two-point interpolation for the simple random walk

Source: `ch-martingales.tex`, proof of `martrepr`, lines 404–414. Once the
past increments are fixed, the source evaluates the last-coordinate function
at the two possible values `-1` and `1`, then writes its value at the realized
increment as the corresponding affine interpolation. This module formalizes
that pointwise algebraic step only; it does not construct the measurable
function of the past or prove the conditional-expectation identity.
-/

namespace ProSto.Martingales

/-- A function evaluated at a sign is the interpolation of its values at
`-1` and `1` with the indicator weights used in the proof of `martrepr`. -/
theorem simple_walk_two_point_decomposition
    (f : ℝ → ℝ) (z : ℝ) (hz : z = -1 ∨ z = 1) :
    f z = f (-1) * ((1 - z) / 2) + f 1 * ((1 + z) / 2) := by
  rcases hz with rfl | rfl <;> simp

/-- The same two-point calculation, regrouped into the conditional mean plus
the predictable coefficient times the last increment, as in the next display
of the source proof. -/
theorem simple_walk_two_point_affine_decomposition
    (f : ℝ → ℝ) (z : ℝ) (hz : z = -1 ∨ z = 1) :
    f z = (f 1 + f (-1)) / 2 + ((f 1 - f (-1)) / 2) * z := by
  rw [simple_walk_two_point_decomposition f z hz]
  ring

/-- Isolating the coefficient of the increment gives the source's local
representation `f(z) - average = H z`. -/
theorem simple_walk_two_point_increment_representation
    (f : ℝ → ℝ) (z : ℝ) (hz : z = -1 ∨ z = 1) :
    f z - (f 1 + f (-1)) / 2 = ((f 1 - f (-1)) / 2) * z := by
  rw [simple_walk_two_point_affine_decomposition f z hz]
  ring

end ProSto.Martingales
