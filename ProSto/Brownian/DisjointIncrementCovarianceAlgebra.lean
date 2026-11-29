import Mathlib

/-!
# Algebraic covariance cancellation for disjoint increments

Source: `ch-brownien.tex`, reverse proof of Theorem `bmcov`, lines 303–311.
Under the covariance kernel `min`, the covariance of increments on ordered,
disjoint intervals reduces to this four-term expression. This module proves
only its algebraic cancellation; it does not derive independence of the
increments.
-/

namespace ProSto.Brownian

/-- The four `min` terms in the covariance of increments on `[s,t]` and
`[u,v]` cancel when `s ≤ t ≤ u ≤ v`, as in the displayed calculation for
`bmcov`. -/
theorem disjoint_increment_covariance_min_eq_zero
    {s t u v : ℝ} (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) :
    min t v + min s u - min t u - min s v = 0 := by
  have hsv : s ≤ v := le_trans (le_trans hst htu) huv
  have hsu : s ≤ u := le_trans hst htu
  have htv : t ≤ v := le_trans htu huv
  rw [min_eq_left htv, min_eq_left hsu, min_eq_left htu, min_eq_left hsv]
  ring

end ProSto.Brownian
