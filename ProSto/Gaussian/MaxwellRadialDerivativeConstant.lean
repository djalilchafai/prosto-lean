import Mathlib

/-!
# Constancy of the radial derivative in Maxwell's argument

Source: `ch-gaussiennes.tex`, proof of theorem `maxwell`, smooth positive-density
case, lines 406–420. The text observes that the first coordinate derivative
`2 g'(|x|²) x₁` depends only on `x₁`; varying a second coordinate, available
because `n ≥ 2`, forces `g'` to be constant.

This module formalizes that deterministic two-coordinate inference on positive
squared radii. The premise records the conclusion of the preceding derivative
identities. Continuity at radius zero, the derivation of those identities from
the density, and the later affine form and normalization of `g` remain separate.
-/

namespace ProSto.Gaussian.MaxwellRadialDerivativeConstant

/-- If `2 g'(x₁²+x₂²) x₁` depends only on `x₁`, then `g'` is constant on
    positive squared radii. The second coordinate is the direction in which
    the radius can vary while the first coordinate stays fixed. -/
theorem radialDerivative_constant_on_pos
    (g' : ℝ → ℝ)
    (hdepends : ∀ a b c : ℝ, a ≠ 0 →
      2 * g' (a ^ 2 + b ^ 2) * a = 2 * g' (a ^ 2 + c ^ 2) * a) :
    ∀ u v : ℝ, 0 < u → 0 < v → g' u = g' v := by
  intro u v hu hv
  let r : ℝ := min u v / 2
  have hrpos : 0 < r := by
    dsimp [r]
    positivity
  have hru : r < u := by
    dsimp [r]
    have hmin : min u v ≤ u := min_le_left _ _
    linarith
  have hrv : r < v := by
    dsimp [r]
    have hmin : min u v ≤ v := min_le_right _ _
    linarith
  let a : ℝ := Real.sqrt r
  let b : ℝ := Real.sqrt (u - r)
  let c : ℝ := Real.sqrt (v - r)
  have ha : a ≠ 0 := by
    dsimp [a]
    exact ne_of_gt (Real.sqrt_pos.2 hrpos)
  have habs : a ^ 2 + b ^ 2 = u := by
    rw [show a = Real.sqrt r by rfl,
      show b = Real.sqrt (u - r) by rfl,
      Real.sq_sqrt (le_of_lt hrpos),
      Real.sq_sqrt (sub_nonneg.mpr hru.le)]
    dsimp [r]
    ring
  have hacs : a ^ 2 + c ^ 2 = v := by
    rw [show a = Real.sqrt r by rfl,
      show c = Real.sqrt (v - r) by rfl,
      Real.sq_sqrt (le_of_lt hrpos),
      Real.sq_sqrt (sub_nonneg.mpr hrv.le)]
    dsimp [r]
    ring
  have h := hdepends a b c ha
  rw [habs, hacs] at h
  have hmul : (2 * a) * g' u = (2 * a) * g' v := by nlinarith [h]
  have hcoef : (2 : ℝ) * a ≠ 0 := mul_ne_zero (by norm_num) ha
  exact mul_left_cancel₀ hcoef hmul

end ProSto.Gaussian.MaxwellRadialDerivativeConstant
