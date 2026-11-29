import Mathlib

/-!
# The strict-return-probability consequence in `MarkovGH`

Source: `ch-markov.tex`, theorem `MarkovGH`, item (i), especially the final
sentence at line 726. The source first establishes
`Pˣ(N_x = ∞) = ρ(x,x) Pˣ(N_x = ∞)` and then states that this probability is
zero when `ρ(x,x) < 1`.

This file formalizes only that final scalar implication. The probabilistic
factorization is an explicit premise here; deriving it from the strong Markov
property is a separate step.
-/

namespace ProSto.Markov

/-- A probability fixed by multiplication by a scalar strictly below one
must vanish. This is the algebraic consequence used for `Pˣ(N_x = ∞)` in
`MarkovGH` (i). -/
theorem probability_fixedPoint_eq_zero_of_factor_lt_one
    (p ρ : ℝ) (hFactor : p = ρ * p) (hρ : ρ < 1) : p = 0 := by
  have hmul : (1 - ρ) * p = 0 := by nlinarith [hFactor]
  have hpositive : 0 < 1 - ρ := by linarith
  rcases mul_eq_zero.mp hmul with hzero | hzero
  · linarith
  · exact hzero

end ProSto.Markov
