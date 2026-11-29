import ProSto.Martingales.ContinuousLocalSourceDefinitions

/-! Actual event gates at stopping times, preserving stopping and countable
raw range, and strict comparison events in both stopped sigma algebras. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_stoppingEventGate {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (E : Set Ω)
    (ω : Ω) : WithTop ℝ≥0 := by
  classical
  exact if ω ∈ E then τ ω else ⊤

 theorem continuousLocal_stoppingEventGate_isStoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (E : Set Ω) (hE : MeasurableSet[hτ.measurableSpace] E) :
    IsStoppingTime F (continuousLocal_stoppingEventGate τ E) := by
  intro t
  have hh := ((hτ.measurableSet E).mp hE).2 t
  convert hh using 1
  ext ω
  by_cases hω : ω ∈ E <;> simp [continuousLocal_stoppingEventGate,hω]
  exact not_le.mpr (WithTop.coe_lt_top t)

 theorem continuousLocal_stoppingEventGate_countable_range {Ω : Type*}
    (τ : Ω → WithTop ℝ≥0) (hτ : (range τ).Countable) (E : Set Ω) :
    (range (continuousLocal_stoppingEventGate τ E)).Countable := by
  apply (hτ.union (Set.countable_singleton ⊤)).mono
  rintro _ ⟨ω,rfl⟩
  by_cases hω : ω ∈ E
  · exact Or.inl ⟨ω,by simp [continuousLocal_stoppingEventGate,hω]⟩
  · exact Or.inr (by simp [continuousLocal_stoppingEventGate,hω])

 theorem continuousLocal_stopping_lt_event_at_left {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {τ σ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ) :
    MeasurableSet[hτ.measurableSpace] {ω | τ ω < σ ω} := by
  have hh := (hσ.measurableSet_stopping_time_le hτ).compl
  convert hh using 1
  ext ω
  simp

 theorem continuousLocal_stopping_lt_event_at_right {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {τ σ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ) :
    MeasurableSet[hσ.measurableSpace] {ω | τ ω < σ ω} := by
  have hh := (hσ.measurableSet_le_stopping_time hτ).compl
  convert hh using 1
  ext ω
  simp

end
end ProSto.Martingales
