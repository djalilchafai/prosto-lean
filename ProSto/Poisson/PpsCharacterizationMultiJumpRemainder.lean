import Mathlib

/-!
# The probability of two or more short-interval jumps is `o(ε)`

Source: `ch-poisson.tex:895–898`, the first step of (iv)⇒(iii). Given the
uniform zero- and one-jump expansions in (iv), and normalization of the
increment-count probabilities, the remaining probability is the negative sum
of the two first-order remainders. We encode uniformity by requiring the
remainder functions not to depend on the base time `t`. The identification of
these real functions with probabilities and their normalization are explicit
interfaces; this module proves the source's analytic consequence only.
-/

open Filter
open scoped Topology

namespace ProSto.Poisson

/-- If the zero- and one-jump probabilities have uniform first-order
expansions and all increment probabilities sum to one, then the probability
of two or more jumps is uniformly `o(ε)`. -/
theorem poisson_multi_jump_probability_littleO
    (rate : ℝ)
    (zeroError oneError : ℝ → ℝ)
    (pZero pOne pMulti : ℝ → ℝ → ℝ)
    (hZeroExpansion :
      (fun ε : ℝ => zeroError ε) =o[𝓝[>] (0 : ℝ)] fun ε => ε)
    (hOneExpansion :
      (fun ε : ℝ => oneError ε) =o[𝓝[>] (0 : ℝ)] fun ε => ε)
    (hZero : ∀ t ε, pZero t ε = 1 - rate * ε + zeroError ε)
    (hOne : ∀ t ε, pOne t ε = rate * ε + oneError ε)
    (hNormalize : ∀ t ε, pZero t ε + pOne t ε + pMulti t ε = 1) :
    ∀ t : ℝ,
      (fun ε : ℝ => pMulti t ε) =o[𝓝[>] (0 : ℝ)] fun ε => ε := by
  intro t
  have hErrors :
      (fun ε : ℝ => -(zeroError ε + oneError ε)) =o[𝓝[>] (0 : ℝ)]
        fun ε => ε := by
    simpa [Pi.add_apply] using (hZeroExpansion.add hOneExpansion).neg_left
  have hPointwise (ε : ℝ) : pMulti t ε = -(zeroError ε + oneError ε) := by
    have h := hNormalize t ε
    rw [hZero t ε, hOne t ε] at h
    linarith
  have hEq : (fun ε : ℝ => pMulti t ε) =
      fun ε => -(zeroError ε + oneError ε) := by
    funext ε
    exact hPointwise ε
  rw [hEq]
  exact hErrors

end ProSto.Poisson
