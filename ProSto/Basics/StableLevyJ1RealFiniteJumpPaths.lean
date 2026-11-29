import ProSto.Basics.StableLevyJ1FiniteJumpContinuity
import ProSto.Basics.StableLevyJ1SeparableMeasurable
import Mathlib.Topology.Order.ProjIcc

/-! Finite-prefix jump paths with real arrival times. Arrivals after the
terminal time contribute zero, and arrivals at or before zero give a
constant initial contribution. All parameters are totalized; endpoint
continuity will require avoiding zero and one under the limit law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyJ1ClippedTime (u : ℝ) : StableLevyJ1Time := Set.projIcc 0 1 (by norm_num) u

theorem stableLevyJ1ClippedTime_continuous : Continuous stableLevyJ1ClippedTime :=
  continuous_projIcc (h := by norm_num)

def stableLevyJ1RealFiniteJumpPath {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (z : ι → ℝ) : StableLevyJ1Path :=
  stableLevyJ1FiniteJumpPath (fun i => stableLevyJ1ClippedTime (u i))
    (fun i => if u i ≤ 1 then z i else 0)

theorem stableLevyJ1RealFiniteJumpPath_apply {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (z : ι → ℝ) (t : StableLevyJ1Time) :
    (stableLevyJ1RealFiniteJumpPath u z).val t = ∑ i,if u i ≤ (t : ℝ) then z i else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  change (if u i ≤ 1 then z i else 0)*stableLevyJ1CutJump (stableLevyJ1ClippedTime (u i)) t = _
  by_cases hu : u i ≤ 1
  · simp only [ite_eq_left hu]
    have he : t < stableLevyJ1ClippedTime (u i) ↔ (t : ℝ) < u i := by
      change (t : ℝ) < max 0 (min 1 (u i)) ↔ _
      rw [lt_max_iff,min_eq_right hu]
      exact or_iff_right (not_lt.mpr t.property.1)
    by_cases ht : u i ≤ (t : ℝ)
    · simp [stableLevyJ1CutJump,he,ht,not_lt.mpr ht]
    · simp [stableLevyJ1CutJump,he,ht,lt_of_not_ge ht]
  · have ht : ¬u i ≤ (t : ℝ) := fun hh => hu (hh.trans t.property.2)
    simp [hu,ht]

theorem stableLevyJ1RealFiniteJumpPath_measurable (k : ℕ) :
    Measurable (fun q : (Fin k → ℝ) × (Fin k → ℝ) => stableLevyJ1RealFiniteJumpPath q.1 q.2) := by
  apply stableLevyJ1Path_measurable_of_coordinates
  intro t
  simp_rw [stableLevyJ1RealFiniteJumpPath_apply]
  apply Finset.measurable_sum
  intro i hi
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const

end ProSto.Basics
