import ProSto.Markov.WeakMarkovMeasureCylinderSlice

/-!
# The actual positive first-return time

Source: `ch-markov.tex:rec-mux-inv`, lines 1732–1799. The Option-valued
first return below is constructed from a trajectory. Its survival events are
measurable; the first-return contract holds on exactly those paths starting
at the designated state, rather than being imposed on all of path space.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- The first positive visit to `x`; `none` denotes that no such visit exists. -/
def actualFirstReturn {E : Type*} (x : E) (ω : ℕ → E) : Option ℕ := by
  classical
  exact if h : ∃ n : ℕ, 0 < n ∧ ω n = x then some (Nat.find h) else none

theorem actualFirstReturn_spec {E : Type*} (x : E) (ω : ℕ → E)
    (hzero : ω 0 = x) :
    FirstReturnTimeAt (fun n ω => ω n) x (actualFirstReturn x) ω := by
  classical
  refine ⟨hzero, ?_⟩
  unfold actualFirstReturn
  split_ifs with h
  · exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2,
      fun k hk hkt hx => Nat.find_min h hkt ⟨hk, hx⟩⟩
  · intro n hn hx
    exact h ⟨n, hn, hx⟩

/-- The survival event depends only on the finite observed history. -/
theorem before_actualFirstReturn_iff {E : Type*} (x : E) (ω : ℕ → E) (n : ℕ) :
    beforeReturnTime (actualFirstReturn x) n ω ↔
      ∀ k : ℕ, 0 < k → k ≤ n → ω k ≠ x := by
  classical
  unfold beforeReturnTime actualFirstReturn
  split_ifs with h
  · change n < Nat.find h ↔ _
    constructor
    · intro hn k hk hkn hx
      exact Nat.find_min h (lt_of_le_of_lt hkn hn) ⟨hk, hx⟩
    · intro hn
      by_contra hle
      exact hn _ (Nat.find_spec h).1 (by omega) (Nat.find_spec h).2
  · simp only [true_iff]
    intro k hk _ hx
    exact h ⟨k, hk, hx⟩

theorem measurableSet_before_actualFirstReturn {E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] (x : E) (n : ℕ) :
    MeasurableSet {ω : ℕ → E | beforeReturnTime (actualFirstReturn x) n ω} := by
  have hset : {ω : ℕ → E | beforeReturnTime (actualFirstReturn x) n ω} =
      ⋂ k : ℕ, ⋂ (_ : 0 < k), ⋂ (_ : k ≤ n), {ω | ω k ≠ x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, before_actualFirstReturn_iff, Set.mem_iInter]
  rw [hset]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ =>
      ((measurableSet_singleton x).preimage (measurable_pi_apply k)).compl

/-- Finiteness is exactly the existence of a positive return, including on
paths which do not start at `x`. -/
theorem actualFirstReturn_isSome_iff {E : Type*} (x : E) (ω : ℕ → E) :
    (∃ t, actualFirstReturn x ω = some t) ↔ ∃ n : ℕ, 0 < n ∧ ω n = x := by
  classical
  unfold actualFirstReturn
  split_ifs with h <;> simp [h]

end ProSto.Markov
