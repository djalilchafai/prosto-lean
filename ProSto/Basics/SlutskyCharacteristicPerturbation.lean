import Mathlib

/-!
# Pointwise split in the characteristic-function proof of Slutsky's lemma

Source: `ch-rappels.tex`, proof of “Lemme de Slutsky”, lines 599–613. The
course uses uniform continuity of `u ↦ exp(i u)` to choose a near-event bound,
and the bound `|exp(iu)-exp(iv)| ≤ 2` on the complementary event. This module
formalizes the resulting pointwise split, retaining that split as an indicator.
The uniform-continuity estimate is an explicit hypothesis representing the
choice of `η` in the text; this is only the pointwise substep, not the full
expectation estimate or Slutsky theorem.
-/

namespace ProSto.Basics

/-- Pointwise form of the split used in `ch-rappels.tex:607–613`. On the
`η`-near event, assume the modulus difference is at most `ε`; on its
complement, the unit-modulus exponentials differ by at most two. The indicator
is represented by the conditional expression in the conclusion. -/
theorem characteristic_exponential_split
    (s u v η ε : ℝ) (hε : 0 < ε) (h_uniform : |u - v| < η →
      ‖Complex.exp ((s * u : ℝ) * Complex.I) - Complex.exp ((s * v : ℝ) * Complex.I)‖ ≤ ε) :
    ‖Complex.exp ((s * u : ℝ) * Complex.I) - Complex.exp ((s * v : ℝ) * Complex.I)‖ ≤
      2 * (if η ≤ |u - v| then 1 else 0) + ε := by
  by_cases h_bad : η ≤ |u - v|
  · calc
      ‖Complex.exp ((s * u : ℝ) * Complex.I) - Complex.exp ((s * v : ℝ) * Complex.I)‖ ≤
          ‖Complex.exp ((s * u : ℝ) * Complex.I)‖ + ‖Complex.exp ((s * v : ℝ) * Complex.I)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
      _ ≤ 2 * (if η ≤ |u - v| then 1 else 0) + ε := by simp [h_bad]; linarith
  · have h_near : |u - v| < η := lt_of_not_ge h_bad
    simpa [h_bad] using h_uniform h_near

end ProSto.Basics
