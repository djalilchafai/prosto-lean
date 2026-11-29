import Mathlib

/-!
# Initial marginal vector from the source start condition

Source: `ch-poisson.tex:913–914`. If the process starts at zero almost surely,
the time-zero count has mass one at 0 and zero at every positive integer. The
identity between the real marginal and the event probability is left visible
as the definition/representation interface for a chosen process model.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Poisson

/-- The source condition `N₀=0` determines every time-zero marginal. -/
theorem pps_initial_marginal_of_ae_start
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℝ → Ω → ℕ) (p : ℝ → ℕ → ℝ)
    (hStart : N 0 =ᵐ[μ] fun _ => 0)
    (hMarginal : ∀ m : ℕ,
      p 0 m = (μ {ω | N 0 ω = m}).toReal) :
    ∀ m : ℕ, p 0 m = if m = 0 then 1 else 0 := by
  intro m
  have hEvent : {ω | N 0 ω = m} =ᵐ[μ]
      (if m = 0 then (Set.univ : Set Ω) else ∅) := by
    filter_upwards [hStart] with ω hω
    by_cases hm : m = 0
    · subst m
      simp [hω]
    · have hm' : 0 ≠ m := fun h => hm h.symm
      simp [hω, hm, hm']
  rw [hMarginal m, measure_congr hEvent]
  by_cases hm : m = 0
  · simp [hm]
  · simp [hm]

end ProSto.Poisson
