import ProSto.Markov.FiniteSetTracePositivePaths
import ProSto.Markov.SourceCommunicationRelation

/-! The directed transition graph and communication in `ch-markov.tex` lines 863–869. -/

open scoped ENNReal
namespace ProSto.Markov

variable {E : Type*} [DecidableEq E] (K : E → E → ℝ≥0∞)

/-- The first n edges of a vertex sequence witness positivity of the n-step entry,
and every positive entry admits such a witness of the same length. -/
theorem kernelPower_pos_iff_transitionWalk [Countable E] (n : ℕ) (x y : E) :
    0 < countableKernelPower K n x y ↔
      ∃ w : ℕ → E, w 0 = x ∧ w n = y ∧ ∀ i < n, 0 < K (w i) (w (i + 1)) := by
  let _ : MeasurableSpace E := ⊤
  let _ : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  refine ⟨finite_positive_path_of_power K n x y, ?_⟩
  rintro ⟨w, rfl, rfl, edges⟩
  induction n with
  | zero => simp [countableKernelPower]
  | succ n ih =>
    have hprefix := ih (fun i hi => edges i (Nat.lt_succ_of_lt hi))
    have last := edges n (Nat.lt_succ_self n)
    exact lt_of_lt_of_le (ENNReal.mul_pos hprefix.ne' last.ne')
      (ENNReal.le_tsum (f := fun z => countableKernelPower K n (w 0) z * K z (w (n+1))) (w n))

/-- A state leads to another precisely along a nonempty walk in the directed
graph of positive one-step probabilities. Both witnesses use the same length. -/
theorem sourceKernelLeads_iff_nonemptyTransitionWalk [Countable E] (x y : E) :
    sourceKernelLeads K x y ↔ ∃ n : ℕ, 0 < n ∧
      ∃ w : ℕ → E, w 0 = x ∧ w n = y ∧ ∀ i < n, 0 < K (w i) (w (i + 1)) :=
  exists_congr fun n => and_congr_right fun _ => kernelPower_pos_iff_transitionWalk K n x y

/-- Communication includes equality, with mutual positive-time reachability
required only in the second disjunct. -/
theorem sourceKernelCommunicates_iff_eq_or_mutually_leads (x y : E) :
    sourceKernelCommunicates K x y ↔ x = y ∨ (sourceKernelLeads K x y ∧ sourceKernelLeads K y x) :=
  Iff.rfl

/-- Communication is reflexive for every state, including a state without a self-loop. -/
theorem sourceKernelCommunicates_self_including_zero_diagonal (x : E) :
    sourceKernelCommunicates K x x ∧ (K x x = 0 → sourceKernelCommunicates K x x) :=
  ⟨sourceKernelCommunicates_refl K x, fun _ => sourceKernelCommunicates_refl K x⟩

end ProSto.Markov
