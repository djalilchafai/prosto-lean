import ProSto.Markov.SourceSequenceConditionalChainRule
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! The finite-history Markov property, its conditional-law formulation,
and the time-dependent cylinder formula in `ch-markov.tex`, lines 110–126. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Markov

variable {Ω E : Type*} [MeasurableSpace Ω]

/-- On each positive history, the conditional probability of the next state
agrees with conditioning on the last state alone. -/
def IsMarkovOnHistories (P : Measure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ (n : ℕ) (x : ℕ → E), 0 < P (sequenceHistoryEvent X x n) → ∀ y : E,
    P[{ω | X (n + 1) ω = y} | sequenceHistoryEvent X x n] =
      P[{ω | X (n + 1) ω = y} | {ω | X n ω = x n}]

/-- On a countable discrete state space, the Markov condition on individual
states is equivalent to equality of the entire conditional laws. -/
theorem isMarkovOnHistories_iff_conditional_laws [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E] (P : Measure Ω) (X : ℕ → Ω → E)
    (hX : ∀ n, Measurable (X n)) : IsMarkovOnHistories P X ↔
      ∀ (n : ℕ) (x : ℕ → E), 0 < P (sequenceHistoryEvent X x n) →
        (P[|sequenceHistoryEvent X x n]).map (X (n + 1)) =
          (P[|{ω | X n ω = x n}]).map (X (n + 1)) := by
  have pre (k : ℕ) (y : E) : X k ⁻¹' {y} = {ω | X k ω = y} := by
    ext ω
    simp
  constructor
  · intro h n x hx
    apply Measure.ext_of_singleton
    intro y
    simpa only [Measure.map_apply (hX _) (measurableSet_singleton y), pre] using h n x hx y
  · intro h n x hx y
    have heq := congrArg (fun ν : Measure E => ν {y}) (h n x hx)
    simpa only [Measure.map_apply (hX _) (measurableSet_singleton y), pre] using heq

/-- Under the finite-history Markov property, the probability of any word
is the initial mass times the product of its time-dependent transition
probabilities. The Markov condition is needed only at positive histories. -/
theorem IsMarkovOnHistories.cylinder_probability [MeasurableSpace E]
    [MeasurableSingletonClass E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} (h : IsMarkovOnHistories P X) (hX : ∀ n, Measurable (X n))
    (x : ℕ → E) (m : ℕ) :
    P (sequenceHistoryEvent X x m) = P {ω | X 0 ω = x 0} *
      ∏ n ∈ Finset.range m, P[{ω | X (n + 1) ω = x (n + 1)} | {ω | X n ω = x n}] := by
  have full := sequenceHistory_probability_chain_rule P X hX x
  induction m with
  | zero => simpa using full 0
  | succ n ih =>
    have step : P (sequenceHistoryEvent X x (n + 1)) =
        P (sequenceHistoryEvent X x n) *
          P[{ω | X (n + 1) ω = x (n + 1)} | sequenceHistoryEvent X x n] := by
      rw [full (n + 1), full n, Finset.prod_range_succ, mul_right_comm]
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, step]
    by_cases hz : P (sequenceHistoryEvent X x n) = 0
    · simp [hz]
    · rw [h n x (pos_iff_ne_zero.mpr hz) (x (n + 1))]

end ProSto.Markov
