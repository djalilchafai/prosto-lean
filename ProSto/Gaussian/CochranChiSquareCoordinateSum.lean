import ProSto.Gaussian.CochranDiagonalizationBridge
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# The coordinate-sum definition of the chi-square law

Source: `ch-gaussiennes.tex`, definition of `χ²(d)` preceding Cochran and
proof lines 329–342. The course defines this law as a sum of squares of
independent standard normal coordinates. Mathlib represents the standard
Gaussian on a finite-dimensional Euclidean space as the image of a product of
one-dimensional standard Gaussian measures. This file makes that definition
explicit as a measure identity. It does not yet identify the law of the
diagonal projection `D Z` with `χ²(d)`.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- Under the product law of independent standard normal coordinates, their
sum of squares has exactly the course's chi-square law. -/
theorem chiSquareLaw_eq_product_sum_squares (d : ℕ) :
    chiSquareLaw d =
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map
        (fun z => ∑ i : Fin d, z i ^ 2) := by
  rw [chiSquareLaw, ← map_pi_eq_stdGaussian]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp [EuclideanSpace.real_norm_sq_eq]

/-- The coordinate variables in the product representation used above are
mutually independent, as required by the course's definition of `χ²(d)`. -/
theorem standardNormalCoordinates_iIndep (d : ℕ) :
    iIndepFun (fun i (z : Fin d → ℝ) => z i)
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
  exact iIndepFun_pi (fun _ => aemeasurable_id)

end ProSto.Gaussian
