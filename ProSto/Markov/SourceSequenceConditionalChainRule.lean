import Mathlib.Probability.ConditionalProbability

/-! The successive-conditioning formula and null-history observation in
`ch-markov.tex`, lines 90–96, concern an arbitrary stochastic sequence. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

variable {Ω E : Type*}

/-- The event that the observations agree with `x` at times `0, …, m`. -/
def sequenceHistoryEvent (X : ℕ → Ω → E) (x : ℕ → E) (m : ℕ) : Set Ω :=
  {ω | ∀ k ≤ m, X k ω = x k}

private theorem history_zero (X : ℕ → Ω → E) (x : ℕ → E) :
    sequenceHistoryEvent X x 0 = {ω | X 0 ω = x 0} := by
  ext ω
  simp [sequenceHistoryEvent]

private theorem history_succ (X : ℕ → Ω → E) (x : ℕ → E) (n : ℕ) :
    sequenceHistoryEvent X x (n + 1) =
      sequenceHistoryEvent X x n ∩ {ω | X (n + 1) ω = x (n + 1)} := by
  ext ω
  change (∀ k ≤ n + 1, X k ω = x k) ↔ (∀ k ≤ n, X k ω = x k) ∧ _
  constructor
  · exact fun h => ⟨fun k hk => h k (Nat.le_succ_of_le hk), h _ le_rfl⟩
  · rintro ⟨h, hl⟩ k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact hl
    · exact h k (Nat.le_of_lt_succ hlt)

variable [MeasurableSpace Ω]

/-- A null finite history has null probability at every longer horizon. -/
theorem sequenceHistory_measure_zero_of_prefix (P : Measure Ω) (X : ℕ → Ω → E)
    (x : ℕ → E) {n m : ℕ} (hnm : n ≤ m) (h : P (sequenceHistoryEvent X x n) = 0) :
    P (sequenceHistoryEvent X x m) = 0 := by
  apply measure_mono_null _ h
  intro ω hω k hk
  exact hω k (hk.trans hnm)

/-- Successive conditioning on all observations up to each time gives the
probability of the entire prescribed finite history. -/
theorem sequenceHistory_probability_chain_rule [MeasurableSpace E] [MeasurableSingletonClass E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → E)
    (hX : ∀ k, Measurable (X k)) (x : ℕ → E) (m : ℕ) :
    P (sequenceHistoryEvent X x m) =
      (∏ n ∈ Finset.range m, P[{ω | X (n + 1) ω = x (n + 1)} | sequenceHistoryEvent X x n]) *
        P {ω | X 0 ω = x 0} := by
  have hatom (k : ℕ) : MeasurableSet {ω | X k ω = x k} :=
    (hX k) (measurableSet_singleton (x k))
  have hhistory (n : ℕ) : MeasurableSet (sequenceHistoryEvent X x n) := by
    induction n with
    | zero => simpa only [history_zero] using hatom 0
    | succ n ih => exact history_succ X x n ▸ ih.inter (hatom (n + 1))
  induction m with
  | zero => simp [history_zero]
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ← ih, mul_comm,
      cond_mul_eq_inter (hhistory m), ← history_succ]

end ProSto.Markov
