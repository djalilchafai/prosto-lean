import Mathlib

/-!
# Geometric waiting times and memorylessness

This file formalizes the tail-sequence step in the proof of the geometric
memorylessness characterization. It does not yet formalize the surrounding
probability-law equivalence.

Source: `ch-poisson.tex`, Lemma `geomem`, proof at lines 81–83.
The source observes that the memorylessness condition yields
`G (n + m) = G n * G m`, then concludes `G n = G 1 ^ n` by induction. The
normalization `G 0 = 1` comes from the definition `G n = P(X > n)` for a
positive-integer-valued waiting time.
-/

namespace ProSto.Poisson.GeometricMemorylessness

/-- The tail identity from the source proof forces the tail to be geometric.

This is the exact induction step used in `ch-poisson.tex:81–83`, Lemma `geomem`:
`G(n+m)=G(n)G(m)`, with `G(0)=1`, gives `G(n)=G(1)^n`. -/
theorem tail_is_power_of_first_tail
    (tailProbability : ℕ → ℝ)
    (tail_at_zero : tailProbability 0 = 1)
    (memoryless_tail_identity :
      ∀ n m : ℕ, tailProbability (n + m) = tailProbability n * tailProbability m) :
    ∀ n : ℕ, tailProbability n = tailProbability 1 ^ n := by
  intro n
  induction n with
  | zero =>
      simpa using tail_at_zero
  | succ n induction_hypothesis =>
      calc
        tailProbability (n + 1)
            = tailProbability n * tailProbability 1 := by
                simpa using memoryless_tail_identity n 1
        _ = tailProbability 1 ^ n * tailProbability 1 := by
                rw [induction_hypothesis]
        _ = tailProbability 1 ^ (n + 1) := by
                rw [pow_succ]

end ProSto.Poisson.GeometricMemorylessness
