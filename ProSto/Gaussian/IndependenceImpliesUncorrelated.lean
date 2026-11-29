import Mathlib.Probability.Moments.Covariance

/-!
# Independence implies zero covariance

Source: `ch-gaussiennes.tex`, proof of Theorem `vgcov`, (ii), lines 206–210.
The course notes that (a)⇒(b)⇒(c) is general and not Gaussian. This module
formalizes the elementary implication that independent square-integrable real
variables have zero covariance. It expands covariance into
`E[XY] - E[X]E[Y]` and uses independence to factor `E[XY]`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace ProSto.Gaussian

/-- Independent square-integrable real variables are uncorrelated. The proof
uses the covariance expansion and the factorization of the product integral,
not the packaged covariance-zero theorem. -/
theorem covariance_eq_zero_of_independent
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[μ] Y) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    covariance X Y μ = 0 := by
  rw [covariance_eq_sub hX hY]
  rw [hXY.integral_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable]
  ring

end ProSto.Gaussian
