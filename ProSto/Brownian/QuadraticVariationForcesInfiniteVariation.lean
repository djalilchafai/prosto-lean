import Mathlib

/-!
# A positive quadratic-variation limit forces infinite variation

Source: `ch-brownien.tex`, proof of `bmvar` (ii), lines 548–561.
The source bounds the variation sum below by the sum of squared increments
divided by their largest absolute value. This file isolates the limiting
argument for real sequences; it does not construct Brownian partitions or
derive either of its two convergence hypotheses.
-/

open Filter Topology

namespace ProSto.Brownian

/-- If nonnegative variation sums dominate the quadratic sums divided by a
maximum increment, a positive limit for the quadratic sums and a zero limit
for the maximum force the variation sums to tend to infinity. This is the
last numerical passage in the source's lower bound for `r₁(δᵏ)`. -/
theorem variation_tendsto_top_of_quadratic_limit_and_maximum_tendsto_zero
    (quadratic variation maximum : ℕ → ℝ) (limit : ℝ)
    (hlimit : 0 < limit)
    (hquadratic : Tendsto quadratic atTop (𝓝 limit))
    (hmaximum : Tendsto maximum atTop (𝓝 0))
    (hmaximum_nonneg : ∀ n, 0 ≤ maximum n)
    (hbound : ∀ n, quadratic n ≤ maximum n * variation n) :
    Tendsto variation atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro bound
  let C := max bound 0 + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hboundC : bound < C := by
    dsimp [C]
    exact lt_of_le_of_lt (le_max_left _ _) (by linarith)
  have hq_event : ∀ᶠ n in atTop, limit / 2 < quadratic n := by
    have h := (tendsto_order.1 hquadratic).1 (limit / 2) (by linarith)
    exact h
  have hm_event : ∀ᶠ n in atTop, maximum n < limit / (2 * C) := by
    have h := (tendsto_order.1 hmaximum).2 (limit / (2 * C)) (by positivity)
    exact h
  filter_upwards [hq_event, hm_event] with n hq hm
  by_contra hn
  have hvariation_lt : variation n < bound := lt_of_not_ge hn
  have hvariation_le : variation n ≤ bound := le_of_lt hvariation_lt
  have hvariation_le_C : variation n ≤ C := hvariation_le.trans (le_of_lt hboundC)
  have hproduct_le : maximum n * variation n ≤ maximum n * C :=
    mul_le_mul_of_nonneg_left hvariation_le_C (hmaximum_nonneg n)
  have hproduct_lt : maximum n * C < limit / 2 := by
    have hmul : maximum n * (2 * C) < limit := by
      calc
        maximum n * (2 * C) < (limit / (2 * C)) * (2 * C) :=
          mul_lt_mul_of_pos_right hm (by positivity)
        _ = limit := by field_simp [ne_of_gt hCpos]
    nlinarith [hmul]
  have hquad_lt : quadratic n < limit / 2 :=
    (hbound n).trans_lt (hproduct_le.trans_lt hproduct_lt)
  linarith

end ProSto.Brownian
