import ProSto.Martingales.ContinuousLocalCountableStoppingAdaptation

/-! Running finite maxima retain actual stopping and raw countability.
No measurability repair on exceptional samples is used. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_stoppingRunningMax {Ω : Type*} (s : ℕ → Ω → ℝ≥0∞) : ℕ → Ω → ℝ≥0∞
  | 0 => s 0
  | n+1 => fun ω => max (continuousLocal_stoppingRunningMax s n ω) (s (n+1) ω)

 theorem continuousLocal_stoppingRunningMax_isStoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (s : ℕ → Ω → ℝ≥0∞) (hs : ∀ n, IsStoppingTime F (s n)) (n : ℕ) :
    IsStoppingTime F (continuousLocal_stoppingRunningMax s n) := by
  induction n with
  | zero => exact hs 0
  | succ n ih => exact ih.max (hs (n+1))

 theorem continuousLocal_stoppingRunningMax_countable_range {Ω : Type*}
    (s : ℕ → Ω → ℝ≥0∞) (hs : ∀ n, (range (s n)).Countable) (n : ℕ) :
    (range (continuousLocal_stoppingRunningMax s n)).Countable := by
  induction n with
  | zero => exact hs 0
  | succ n ih =>
    apply (ih.union (hs (n+1))).mono
    rintro _ ⟨ω,rfl⟩
    change max (continuousLocal_stoppingRunningMax s n ω) (s (n+1) ω) ∈ _
    rcases le_total (continuousLocal_stoppingRunningMax s n ω) (s (n+1) ω) with h | h
    · rw [max_eq_right h]
      exact Or.inr ⟨ω,rfl⟩
    · rw [max_eq_left h]
      exact Or.inl ⟨ω,rfl⟩

 theorem continuousLocal_stoppingRunningMax_ge {Ω : Type*} (s : ℕ → Ω → ℝ≥0∞)
    (n : ℕ) (ω : Ω) : s n ω ≤ continuousLocal_stoppingRunningMax s n ω := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

 theorem continuousLocal_stoppingRunningMax_monotone {Ω : Type*} (s : ℕ → Ω → ℝ≥0∞)
    (ω : Ω) : Monotone (fun n => continuousLocal_stoppingRunningMax s n ω) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_max_left _ _

 theorem continuousLocal_stoppingRunningMax_le {Ω : Type*} (s τ : ℕ → Ω → ℝ≥0∞)
    (ω : Ω) (hm : Monotone (fun n => τ n ω)) (hle : ∀ n, s n ω ≤ τ n ω) (n : ℕ) :
    continuousLocal_stoppingRunningMax s n ω ≤ τ n ω := by
  induction n with
  | zero => exact hle 0
  | succ n ih => exact max_le (ih.trans (hm (Nat.le_succ n))) (hle (n+1))

end
end ProSto.Martingales
