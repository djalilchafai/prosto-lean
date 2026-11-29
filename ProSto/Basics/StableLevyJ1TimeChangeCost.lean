import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The genuine Skorokhod J1 time-change cost on the unit interval.
Both the time change and the trajectory error are controlled uniformly.
This is a topology prerequisite, not a functional limit theorem. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

abbrev StableLevyJ1Time := unitInterval
abbrev StableLevyJ1TimeChange := StableLevyJ1Time ≃o StableLevyJ1Time

def stableLevyJ1TimeError (σ : StableLevyJ1TimeChange) : ℝ≥0∞ :=
  ⨆ t, edist (σ t) t

def stableLevyJ1SpaceError (f g : StableLevyJ1Time → ℝ) (σ : StableLevyJ1TimeChange) : ℝ≥0∞ :=
  ⨆ t, edist (f (σ t)) (g t)

def stableLevyJ1Cost (f g : StableLevyJ1Time → ℝ) (σ : StableLevyJ1TimeChange) : ℝ≥0∞ :=
  max (stableLevyJ1TimeError σ) (stableLevyJ1SpaceError f g σ)

theorem stableLevyJ1Cost_time_le (f g : StableLevyJ1Time → ℝ)
    (σ : StableLevyJ1TimeChange) (t : StableLevyJ1Time) : edist (σ t) t ≤ stableLevyJ1Cost f g σ :=
  (le_iSup (fun t => edist (σ t) t) t).trans (le_max_left _ _)

theorem stableLevyJ1Cost_space_le (f g : StableLevyJ1Time → ℝ)
    (σ : StableLevyJ1TimeChange) (t : StableLevyJ1Time) : edist (f (σ t)) (g t) ≤ stableLevyJ1Cost f g σ :=
  (le_iSup (fun t => edist (f (σ t)) (g t)) t).trans (le_max_right _ _)

theorem stableLevyJ1Cost_refl (f : StableLevyJ1Time → ℝ) :
    stableLevyJ1Cost f f (OrderIso.refl _) = 0 := by
  simp [stableLevyJ1Cost,stableLevyJ1TimeError,stableLevyJ1SpaceError]

theorem stableLevyJ1Cost_inverse_le (f g : StableLevyJ1Time → ℝ) (σ : StableLevyJ1TimeChange) :
    stableLevyJ1Cost g f σ.symm ≤ stableLevyJ1Cost f g σ := by
  apply max_le
  · apply iSup_le
    intro t
    have h := stableLevyJ1Cost_time_le f g σ (σ.symm t)
    simpa only [OrderIso.apply_symm_apply,edist_comm] using h
  · apply iSup_le
    intro t
    have h := stableLevyJ1Cost_space_le f g σ (σ.symm t)
    simpa only [OrderIso.apply_symm_apply,edist_comm] using h

theorem stableLevyJ1Cost_inverse (f g : StableLevyJ1Time → ℝ) (σ : StableLevyJ1TimeChange) :
    stableLevyJ1Cost g f σ.symm = stableLevyJ1Cost f g σ := by
  apply le_antisymm (stableLevyJ1Cost_inverse_le f g σ)
  simpa only [OrderIso.symm_symm] using stableLevyJ1Cost_inverse_le g f σ.symm

theorem stableLevyJ1Cost_comp (f g h : StableLevyJ1Time → ℝ) (σ μ : StableLevyJ1TimeChange) :
    stableLevyJ1Cost f h (μ.trans σ) ≤ stableLevyJ1Cost f g σ+stableLevyJ1Cost g h μ := by
  apply max_le
  · apply iSup_le
    intro t
    exact (edist_triangle (σ (μ t)) (μ t) t).trans
      (add_le_add (stableLevyJ1Cost_time_le f g σ (μ t)) (stableLevyJ1Cost_time_le g h μ t))
  · apply iSup_le
    intro t
    exact (edist_triangle (f (σ (μ t))) (g (μ t)) (h t)).trans
      (add_le_add (stableLevyJ1Cost_space_le f g σ (μ t)) (stableLevyJ1Cost_space_le g h μ t))

end ProSto.Basics
