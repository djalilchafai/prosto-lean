import Mathlib

/-!
# From conditional tails to the memoryless tail identity

Source: `ch-poisson.tex`, Lemma `geomem`, proof line 81.

The source says that equality of the conditional laws implies
`G (n + m) / G n = G m`, where `G n = P(X > n)`. This file formalizes only
the subsequent algebraic cancellation, assuming that quotient identity; it does
not derive it from conditional probability measures. A conditional probability
on `X > n` is defined only when `G n` is positive, so positivity is explicit
below.
-/

namespace ProSto.Poisson.MemorylessnessToTail

/-- The conditional-tail identity from the source, represented by the ratio of
the probability of `{X > n + m}` to the positive conditioning probability
`P(X > n)`. -/
theorem conditional_tail_identity_gives_tail_multiplication
    (tailProbability : ℕ → ℝ)
    (conditioning_event_positive : ∀ n : ℕ, 0 < tailProbability n)
    (conditional_tail_identity :
      ∀ n m : ℕ,
        tailProbability (n + m) / tailProbability n = tailProbability m)
    (n m : ℕ) :
    tailProbability (n + m) = tailProbability n * tailProbability m := by
  have denominator_nonzero : tailProbability n ≠ 0 :=
    ne_of_gt (conditioning_event_positive n)
  calc
    tailProbability (n + m) =
        (tailProbability (n + m) / tailProbability n) * tailProbability n := by
          rw [div_mul_cancel₀ _ denominator_nonzero]
    _ = tailProbability m * tailProbability n := by
          rw [conditional_tail_identity n m]
    _ = tailProbability n * tailProbability m := by
          rw [mul_comm]

end ProSto.Poisson.MemorylessnessToTail
