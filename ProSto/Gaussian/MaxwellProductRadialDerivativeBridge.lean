import Mathlib

/-!
# The derivative bridge in Maxwell's smooth-density argument

Source: `ch-gaussiennes.tex`, proof of theorem `maxwell`, smooth positive-
density case, lines 406–415. The radial and product representations of
`log f` give two expressions for its derivative in the first coordinate.
The product expression depends only on that coordinate, so varying the second
coordinate leaves the radial derivative unchanged.

This module formalizes that calculus step in two coordinates. The radial and
product identities and differentiability of their one-variable profiles are
explicit premises; deriving those representations from rotation invariance and
the product law is not claimed here.
-/

namespace ProSto.Gaussian

/-- The radial derivative in the first coordinate is independent of the
second coordinate when a function is both radial and a sum of one-coordinate
potentials. This is the source step immediately before the constancy argument
for `g'` in Maxwell's proof. -/
theorem maxwell_radial_derivative_independent_of_second_coordinate
    (g h₁ h₂ : ℝ → ℝ)
    (hRepresentation : ∀ x y : ℝ,
      g (x ^ 2 + y ^ 2) = h₁ x + h₂ y)
    (hDiffG : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ g r)
    (hDiffH₁ : ∀ x : ℝ, DifferentiableAt ℝ h₁ x) :
    ∀ a b c : ℝ, a ≠ 0 →
      2 * deriv g (a ^ 2 + b ^ 2) * a =
        2 * deriv g (a ^ 2 + c ^ 2) * a := by
  intro a b c ha
  have hsqpos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hrb : 0 < a ^ 2 + b ^ 2 := by positivity
  have hrc : 0 < a ^ 2 + c ^ 2 := by positivity
  have hRadialDerivative (y : ℝ) (hy : 0 < a ^ 2 + y ^ 2) :
      HasDerivAt (fun x : ℝ => g (x ^ 2 + y ^ 2))
        (deriv g (a ^ 2 + y ^ 2) * (2 * a)) a := by
    have hOuter : HasDerivAt g (deriv g (a ^ 2 + y ^ 2))
        (a ^ 2 + y ^ 2) := (hDiffG _ hy).hasDerivAt
    have hInner : HasDerivAt (fun x : ℝ => x ^ 2 + y ^ 2) (2 * a) a := by
      convert ((hasDerivAt_id a).pow 2).add_const (y ^ 2) using 1 <;>
        simp [pow_two]
    have hComp := hOuter.comp a hInner
    simpa [Function.comp_def] using hComp
  have hProductDerivative (y : ℝ) :
      HasDerivAt (fun x : ℝ => h₁ x + h₂ y) (deriv h₁ a) a := by
    exact (hDiffH₁ a).hasDerivAt.add_const (h₂ y)
  have hDerivativeEquality (y : ℝ) (hy : 0 < a ^ 2 + y ^ 2) :
      deriv g (a ^ 2 + y ^ 2) * (2 * a) = deriv h₁ a := by
    have hRadial := hRadialDerivative y hy
    have hProduct := hProductDerivative y
    have hProductAsRadial :
        HasDerivAt (fun x : ℝ => g (x ^ 2 + y ^ 2)) (deriv h₁ a) a :=
      hProduct.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => hRepresentation x y)
    exact hRadial.unique hProductAsRadial
  have hb := hDerivativeEquality b hrb
  have hc := hDerivativeEquality c hrc
  have hEqual := hb.trans hc.symm
  nlinarith [hEqual]

end ProSto.Gaussian
