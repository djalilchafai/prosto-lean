import ProSto.Brownian.ItoSourceElementaryCadlagConvention

/-! Actual finite deterministic partitions and original left stochastic
sums. Repeated times and the empty zero-horizon partition are retained;
mesh is the maximum nonnegative gap. No sampling convergence is input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

structure SourceItoDeterministicPartition (T : ℝ≥0) where
  intervals : ℕ
  time : ℕ → ℝ≥0
  monotone : Monotone time
  initial : time 0=0
  terminal : time intervals=T

lemma itoSource_monotone_finite_cell_exists (τ : ℕ → ℝ≥0) (hτ : Monotone τ)
    (n : ℕ) (t : ℝ≥0) (h0 : τ 0 ≤ t) (ht : t < τ n) :
    ∃ i < n, τ i ≤ t ∧ t < τ (i+1) := by
  induction n with
  | zero => exact (not_lt_of_ge h0 ht).elim
  | succ n ih =>
    by_cases hn : t < τ n
    · obtain ⟨i,hi,hle,hlt⟩ := ih hn
      exact ⟨i,hi.trans (Nat.lt_succ_self n),hle,hlt⟩
    · exact ⟨n,Nat.lt_succ_self n,le_of_not_gt hn,ht⟩

namespace SourceItoDeterministicPartition
variable {T : ℝ≥0}

def mesh (π : SourceItoDeterministicPartition T) : ℝ≥0 :=
  (Finset.range π.intervals).sup (fun i => π.time (i+1)-π.time i)

lemma gap_le_mesh (π : SourceItoDeterministicPartition T) {i : ℕ} (hi : i < π.intervals) :
    π.time (i+1)-π.time i ≤ π.mesh := Finset.le_sup (f := fun i => π.time (i+1)-π.time i) (Finset.mem_range.mpr hi)

lemma time_le_horizon (π : SourceItoDeterministicPartition T) {i : ℕ} (hi : i ≤ π.intervals) :
    π.time i ≤ T := (π.monotone hi).trans_eq π.terminal

lemma mesh_le_horizon (π : SourceItoDeterministicPartition T) : π.mesh ≤ T := by
  apply Finset.sup_le
  intro i hi
  exact (tsub_le_self).trans (π.time_le_horizon (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))

lemma exists_cell (π : SourceItoDeterministicPartition T) (t : ℝ≥0) (ht : t < T) :
    ∃ i < π.intervals, π.time i ≤ t ∧ t < π.time (i+1) := by
  apply itoSource_monotone_finite_cell_exists π.time π.monotone π.intervals t
  · rw [π.initial]; exact bot_le
  · exact ht.trans_eq π.terminal.symm

def cellIndex (π : SourceItoDeterministicPartition T) (t : ℝ≥0) : ℕ :=
  if ht : t < T then (π.exists_cell t ht).choose else 0

lemma cellIndex_spec (π : SourceItoDeterministicPartition T) (t : ℝ≥0) (ht : t < T) :
    π.cellIndex t < π.intervals ∧ π.time (π.cellIndex t) ≤ t ∧ t < π.time (π.cellIndex t+1) := by
  simp only [cellIndex,dite_eq_left ht]
  exact (π.exists_cell t ht).choose_spec

lemma cell_unique (π : SourceItoDeterministicPartition T) {i j : ℕ} {t : ℝ≥0}
    (hi : π.time i ≤ t ∧ t < π.time (i+1)) (hj : π.time j ≤ t ∧ t < π.time (j+1)) : i=j := by
  apply le_antisymm
  · by_contra hn
    have hji : j+1 ≤ i := by omega
    exact (not_lt_of_ge ((π.monotone hji).trans hi.1)) hj.2
  · by_contra hn
    have hij : i+1 ≤ j := by omega
    exact (not_lt_of_ge ((π.monotone hij).trans hj.1)) hi.2

def leftTime (π : SourceItoDeterministicPartition T) (t : ℝ≥0) : ℝ≥0 := π.time (π.cellIndex t)

lemma leftTime_le (π : SourceItoDeterministicPartition T) (t : ℝ≥0) (ht : t < T) : π.leftTime t ≤ t :=
  (π.cellIndex_spec t ht).2.1

lemma leftTime_error_le_mesh (π : SourceItoDeterministicPartition T) (t : ℝ≥0) (ht : t < T) :
    t-π.leftTime t ≤ π.mesh :=
  (tsub_le_tsub_right (π.cellIndex_spec t ht).2.2.le _).trans (π.gap_le_mesh (π.cellIndex_spec t ht).1)

def stochasticSum {Ω : Type*} (π : SourceItoDeterministicPartition T)
    (B H : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  itoSourceElementarySum B π.time (fun i => H (π.time i)) π.intervals ω

def stepIntegrand {Ω : Type*} (π : SourceItoDeterministicPartition T)
    (H : ℝ≥0 → Ω → ℝ) (r : ℝ) (ω : Ω) : ℝ :=
  itoSourceElementaryCadlagIntegrand π.time (fun i => H (π.time i)) π.intervals r ω

lemma stochasticSum_empty {Ω : Type*} (π : SourceItoDeterministicPartition T)
    (hn : π.intervals=0) (B H : ℝ≥0 → Ω → ℝ) (ω : Ω) : π.stochasticSum B H ω=0 := by
  simp [stochasticSum,itoSourceElementarySum,hn]

lemma stochasticSum_zero_horizon {Ω : Type*} (π : SourceItoDeterministicPartition 0)
    (B H : ℝ≥0 → Ω → ℝ) (ω : Ω) : π.stochasticSum B H ω=0 := by
  unfold stochasticSum itoSourceElementarySum
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i < π.intervals := Finset.mem_range.mp hi
  have ha : π.time i=0 := le_antisymm (π.time_le_horizon hi'.le) bot_le
  have hb : π.time (i+1)=0 := le_antisymm (π.time_le_horizon (Nat.succ_le_of_lt hi')) bot_le
  simp only [ha,hb,sub_self,mul_zero]

end SourceItoDeterministicPartition
end
end ProSto.Brownian
