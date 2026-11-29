import Mathlib

/-!
# Product of the standard Gaussian exponential factors

Source: `ch-gaussiennes.tex`, proof of theorem `gaudens`, lines 243–249.
The course writes the product of the one-dimensional exponential factors as
the exponential of the sum of squared coordinates. This module formalizes
that algebraic factor only; it does not establish the Gaussian density or the
affine change-of-variables formula.
-/

namespace ProSto.Gaussian

/-- The product of the coordinate exponential factors is the exponential of
the sum of their exponents, as in the standard Gaussian density calculation. -/
theorem standard_gaussian_exponential_product
    {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∏ i, Real.exp (-((x i) ^ 2) / 2)) =
      Real.exp (-(∑ i, (x i) ^ 2) / 2) := by
  rw [← Real.exp_sum]
  congr 1
  calc
    (∑ i, -((x i) ^ 2) / 2) = (∑ i, -((x i) ^ 2)) / 2 := by
      rw [Finset.sum_div]
    _ = -(∑ i, (x i) ^ 2) / 2 := by rw [Finset.sum_neg_distrib]

end ProSto.Gaussian
