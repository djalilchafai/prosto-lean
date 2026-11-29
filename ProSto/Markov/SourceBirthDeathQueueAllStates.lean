import ProSto.Markov.SourceBirthDeathSpecialCases

/-! Repair for ch-markov.tex line 3984–3985: the queue reading of `q(x)` holds
for every state `x`, including `x=0` (empty event, `q(0)=0`). -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- Line 3984–3985, all states: conditionally on `{X_n=x}` (positive
probability), the queue gains a client with probability `p(x)` and loses one
with probability `q(x)`, for every `x` (at `x=0` both sides vanish). -/
theorem birthDeath_queue_conditional_all {p q r : ℕ → ℝ} (h : BirthDeathParams p q r)
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω ℕ)
    (hS : S.transition = birthDeathKernel p q r) (n x : ℕ)
    (hpos : S.measure {ω | S.trajectory ω n = x} ≠ 0) :
    S.measure[|{ω | S.trajectory ω n = x}] {ω | S.trajectory ω (n + 1) = x + 1} = ENNReal.ofReal (p x) ∧
    S.measure[|{ω | S.trajectory ω n = x}] {ω | S.trajectory ω (n + 1) + 1 = x} = ENNReal.ofReal (q x) := by
  have base := birthDeath_queue_conditional h S hS n x hpos
  refine ⟨base.1, ?_⟩
  rcases Nat.eq_zero_or_pos x with hx | hx
  · subst hx
    have hempty : {ω | S.trajectory ω (n + 1) + 1 = 0} = (∅ : Set Ω) := by
      ext ω; simp
    rw [hempty, measure_empty, h.q_zero, ENNReal.ofReal_zero]
  · exact base.2 hx

end ProSto.Markov
