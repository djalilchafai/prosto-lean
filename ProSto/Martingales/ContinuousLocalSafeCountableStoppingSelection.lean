import ProSto.Martingales.ContinuousLocalSafeStoppingMinimum

/-! Actual countably-valued stopping selections from convergent discrete
candidates and a gated fallback. Raw minimum attainment is derived from
actual convergence; no right-continuous or complete filtration is needed. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_noEarlyCandidate {Ω : Type*} (s : ℕ → Ω → WithTop ℝ≥0)
    (τ : Ω → WithTop ℝ≥0) : Set Ω := {ω | ∀ k, τ ω ≤ s k ω}

 def continuousLocal_safeStoppingSelector {Ω : Type*} (s : ℕ → Ω → WithTop ℝ≥0)
    (τ r : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ k, continuousLocal_safeStoppingFamily (fun j => s j ω) (τ ω)
    (continuousLocal_stoppingEventGate r (continuousLocal_noEarlyCandidate s τ) ω) k

 theorem continuousLocal_noEarlyCandidate_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {s : ℕ → Ω → WithTop ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    (hs : ∀ k, IsStoppingTime F (s k)) (hτ : IsStoppingTime F τ) :
    MeasurableSet[hτ.measurableSpace] (continuousLocal_noEarlyCandidate s τ) := by
  have he : continuousLocal_noEarlyCandidate s τ=⋂ k, {ω | τ ω ≤ s k ω} := by ext ω; simp [continuousLocal_noEarlyCandidate]
  rw [he]
  exact MeasurableSet.iInter (fun k => hτ.measurableSet_le_stopping_time (hs k))

 theorem continuousLocal_safeStoppingSelector_family_stopping {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (s : ℕ → Ω → WithTop ℝ≥0) (τ r : Ω → WithTop ℝ≥0)
    (hs : ∀ k, IsStoppingTime F (s k)) (hτ : IsStoppingTime F τ) (hr : IsStoppingTime F r)
    (hle : τ ≤ r) (k : ℕ) : IsStoppingTime F (fun ω =>
      continuousLocal_safeStoppingFamily (fun j => s j ω) (τ ω)
        (continuousLocal_stoppingEventGate r (continuousLocal_noEarlyCandidate s τ) ω) k) := by
  cases k with
  | zero =>
    exact continuousLocal_stoppingEventGate_isStoppingTime F r hr _
      ((IsStoppingTime.measurableSpace_mono hτ hr hle) _ (continuousLocal_noEarlyCandidate_measurable hs hτ))
  | succ k =>
    convert continuousLocal_stoppingEventGate_isStoppingTime F (s k) (hs k) _
      (continuousLocal_stopping_lt_event_at_left (hs k) hτ) using 1
    funext ω
    by_cases h : s k ω < τ ω <;> simp [continuousLocal_safeStoppingFamily,continuousLocal_stoppingEventGate,h]

 theorem continuousLocal_safeStoppingSelector_isStoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (s : ℕ → Ω → WithTop ℝ≥0) (τ r : Ω → WithTop ℝ≥0)
    (hs : ∀ k, IsStoppingTime F (s k)) (hτ : IsStoppingTime F τ) (hr : IsStoppingTime F r)
    (hle : τ ≤ r) (hlim : ∀ ω, Tendsto (fun k => s k ω) atTop (𝓝 (τ ω))) :
    IsStoppingTime F (continuousLocal_safeStoppingSelector s τ r) := by
  exact continuousLocal_attainedInf_isStoppingTime F _
    (continuousLocal_safeStoppingSelector_family_stopping F s τ r hs hτ hr hle)
    (fun ω => continuousLocal_safeStoppingFamily_attains _ _ _ (hlim ω))

 theorem continuousLocal_safeStoppingSelector_countable_range {Ω : Type*}
    (s : ℕ → Ω → WithTop ℝ≥0) (τ r : Ω → WithTop ℝ≥0)
    (hs : ∀ k, (range (s k)).Countable) (hr : (range r).Countable)
    (hlim : ∀ ω, Tendsto (fun k => s k ω) atTop (𝓝 (τ ω))) :
    (range (continuousLocal_safeStoppingSelector s τ r)).Countable := by
  apply continuousLocal_attainedInf_countable_range
  · intro k
    cases k with
    | zero => exact continuousLocal_stoppingEventGate_countable_range r hr _
    | succ k =>
      convert continuousLocal_stoppingEventGate_countable_range (s k) (hs k) {ω | s k ω < τ ω} using 1
      congr 1
      funext ω
      by_cases h : s k ω < τ ω <;> simp [continuousLocal_safeStoppingFamily,continuousLocal_stoppingEventGate,h]
  · exact fun ω => continuousLocal_safeStoppingFamily_attains _ _ _ (hlim ω)

 theorem continuousLocal_safeStoppingSelector_lt {Ω : Type*}
    (s : ℕ → Ω → WithTop ℝ≥0) (τ r : Ω → WithTop ℝ≥0) (ω : Ω)
    (he : ∃ k, s k ω < τ ω) : continuousLocal_safeStoppingSelector s τ r ω < τ ω :=
  continuousLocal_safeStoppingFamily_lt _ _ _ he

end
end ProSto.Martingales
