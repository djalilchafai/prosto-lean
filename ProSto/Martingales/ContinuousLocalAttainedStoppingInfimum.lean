import ProSto.Martingales.ContinuousLocalSourceDefinitions

/-! Countable infima whose minimum is actually attained are stopping times
without a right-continuity assumption. Actual attainment also preserves a
countable raw range. Later constructions must derive this attainment. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_attainedInf_isStoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (τ : ℕ → Ω → WithTop ℝ≥0)
    (hτ : ∀ n, IsStoppingTime F (τ n))
    (hmin : ∀ ω, ∃ n, τ n ω=⨅ k, τ k ω) :
    IsStoppingTime F (fun ω => ⨅ n, τ n ω) := by
  intro t
  have he : {ω | (⨅ n, τ n ω) ≤ (t : WithTop ℝ≥0)}=⋃ n, {ω | τ n ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := hmin ω
      exact ⟨n,hn ▸ h⟩
    · rintro ⟨n,hn⟩
      exact (iInf_le (fun k => τ k ω) n).trans hn
  rw [he]
  exact MeasurableSet.iUnion (fun n => hτ n t)

 theorem continuousLocal_attainedInf_countable_range {Ω : Type*}
    (τ : ℕ → Ω → WithTop ℝ≥0) (hτ : ∀ n, (range (τ n)).Countable)
    (hmin : ∀ ω, ∃ n, τ n ω=⨅ k, τ k ω) :
    (range (fun ω => ⨅ n, τ n ω)).Countable := by
  apply (Set.countable_iUnion hτ).mono
  rintro _ ⟨ω,rfl⟩
  obtain ⟨n,hn⟩ := hmin ω
  exact mem_iUnion.mpr ⟨n,⟨ω,hn⟩⟩

end
end ProSto.Martingales
