import ProSto.Poisson.ExponentialTailPositivity
import ProSto.Poisson.ExponentialTailRational

/-!
# Multiplicative survival tails are exponential powers

Source: `ch-poisson.tex`, proof of Lemma `expmem`, lines 176–185. This theorem
assembles the source's positivity, integer/rational, and right-continuity steps.
It starts from the functional equation for the survival tail; deriving that
equation from conditional-law memorylessness is a separate step.
-/

namespace ProSto.Poisson.ExponentialTailPowerComplete

open Filter Set Topology

/-- A positive, nonincreasing, right-continuous multiplicative tail is its
time-one value raised to the time parameter. The proof composes the explicit
small-ε positivity argument with the integer/rational and right-limit steps. -/
theorem tail_eq_rpow_one
    (G : ℝ → ℝ)
    (G_zero_pos : 0 < G 0)
    (G_mul : ∀ s t, 0 ≤ s → 0 ≤ t → G (s + t) = G s * G t)
    (G_antitone : ∀ s t, 0 ≤ s → s ≤ t → G t ≤ G s)
    (right_continuous : ∀ t, 0 ≤ t →
      Filter.Tendsto G (𝓝[Set.Ioi t] t) (𝓝 (G t))) :
    ∀ t, 0 ≤ t → G t = G 1 ^ t := by
  have hpos :=
    ExponentialTailPositivity.positive_tail_of_rightContinuous_zero
      G G_zero_pos G_mul G_antitone (right_continuous 0 le_rfl)
  exact ExponentialTailRational.tail_eq_rpow_one_of_multiplicative_rightContinuous
    G hpos (by
      have hmul := G_mul 0 0 le_rfl le_rfl
      have hzero : G 0 = G 0 * G 0 := by simpa using hmul
      nlinarith [G_zero_pos, hzero])
    G_mul right_continuous

end ProSto.Poisson.ExponentialTailPowerComplete
