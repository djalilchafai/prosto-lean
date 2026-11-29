import ProSto.Martingales.ContinuousLocalRoundedAnnouncingSequence
import ProSto.Martingales.ContinuousLocalSafeStoppingTailLimit
import ProSto.Martingales.ContinuousLocalClockAnnouncingConvergence

/-! An actual countably valued stopping sequence below a continuous clock
hit almost surely. Raw exceptional samples retain actual stopping times
and countable ranges by the explicit upward-grid fallback. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_safeCountableAnnouncing_exists {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (F : Filtration ℝ≥0 mΩ)
    (α : ℕ → Ω → ℝ≥0∞) (τ : Ω → ℝ≥0∞)
    (hα : ∀ k, IsStoppingTime F (α k)) (hτ : IsStoppingTime F τ)
    (hgap : ∀ k ω, α k ω < τ ω)
    (hlim : ∀ ω, Tendsto (fun k => α k ω) atTop (𝓝 (τ ω))) :
    ∃ R : ℕ → Ω → ℝ≥0∞,
      (∀ k, IsStoppingTime F (R k)) ∧ (∀ k, (range (R k)).Countable) ∧
      ∀ᵐ ω ∂P, (∀ k, R k ω < τ ω) ∧ Tendsto (fun k => R k ω) atTop (𝓝 (τ ω)) := by
  obtain ⟨s,hs,hsc,hsl,he⟩ := continuousLocal_roundedAnnouncingSequence_exists P F α τ hα hτ hgap hlim
  let r : ℕ → Ω → ℝ≥0∞ := fun m => continuousLocal_ceilingTime (continuousLocal_stoppingGridStep m) τ
  have hr (m) : IsStoppingTime F (r m) := continuousLocal_ceilingTime_isStoppingTime F _
    (continuousLocal_stoppingGridStep_pos m) τ hτ
  have hrl (m) : τ ≤ r m := fun ω => continuousLocal_ceilingTime_lower _
    (continuousLocal_stoppingGridStep_pos m) τ ω
  refine ⟨continuousLocal_safeStoppingTail s τ r,
    continuousLocal_safeStoppingTail_isStoppingTime F s τ r hs hτ hr hrl hsl,
    continuousLocal_safeStoppingTail_countable_range s τ r hsc
      (fun m => continuousLocal_ceilingTime_countable_range _ _) hsl,?_⟩
  filter_upwards [he] with ω hω
  have hall (m : ℕ) : ∃ k, s (m+k) ω < τ ω := by
    obtain ⟨k,hk,hkm⟩ := (hω.and (eventually_ge_atTop m)).exists
    exact ⟨k-m,by simpa only [Nat.add_sub_of_le hkm] using hk⟩
  exact ⟨fun m => continuousLocal_safeStoppingSelector_lt _ τ (r m) ω (hall m),
    continuousLocal_safeStoppingTail_tendsto s τ r ω (hsl ω) hall⟩

 theorem continuousLocal_countableClockAnnouncing_exists {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (F : Filtration ℝ≥0 mΩ)
    (C : ℝ≥0 → Ω → ℝ) (hC : StronglyAdapted F C)
    (hc : ∀ ω, Continuous (fun t => C t ω)) (hm : ∀ ω, Monotone (fun t => C t ω))
    (h0 : ∀ ω, C 0 ω=0) (a : ℝ) (ha : 0<a) :
    ∃ R : ℕ → Ω → ℝ≥0∞,
      (∀ k, IsStoppingTime F (R k)) ∧ (∀ k, (range (R k)).Countable) ∧
      ∀ᵐ ω ∂P, (∀ k, R k ω < brownianLevelHittingTime C a ω) ∧
        Tendsto (fun k => R k ω) atTop (𝓝 (brownianLevelHittingTime C a ω)) :=
  continuousLocal_safeCountableAnnouncing_exists P F (continuousLocal_clockAnnouncer C a)
    (brownianLevelHittingTime C a)
    (continuousLocal_clockAnnouncer_isStoppingTime F C hC hc hm h0 a ha)
    (continuousLocal_rawIncreasingHit_isStoppingTime F C hC hc hm h0 a ha.le)
    (fun k ω => continuousLocal_clockAnnouncer_lt C a ha ω (hc ω) (hm ω) (h0 ω) k)
    (fun ω => continuousLocal_clockAnnouncer_tendsto C a ha ω (hc ω) (hm ω) (h0 ω))

end
end ProSto.Martingales
