import Mathlib

/-!
# Diagonal covariance algebra for a Brownian increment

Source: `ch-brownien.tex`, reverse proof of Theorem `bmcov`, lines 303–311.
Under the covariance kernel `min`, the variance of the increment from `s` to
`t` is the four-term expression displayed for the diagonal entries. This
module proves only that algebraic identity.
-/

namespace ProSto.Brownian

/-- The diagonal four-`min` expression equals the interval length, as in the
covariance calculation for `bmcov`. -/
theorem increment_variance_min_eq_sub
    {s t : ℝ} (_hs : 0 ≤ s) (hst : s ≤ t) :
    min t t + min s s - min t s - min s t = t - s := by
  rw [min_self, min_self, min_eq_right hst, min_eq_left hst]
  ring

end ProSto.Brownian
