import ProSto.Basics.StableLevyCountableObservationSelectors

/-! Increasing actual observation grids restricted to a compact time
interval. Their sorted schedules retain every enumerated time in it. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyCountableCompactGrid (u : ℕ → ℝ≥0) (T : ℝ≥0) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i => u i ≤ T)

theorem stableLevyCountableCompactGrid_mono (u : ℕ → ℝ≥0) (T : ℝ≥0) :
    Monotone (stableLevyCountableCompactGrid u T) := by
  intro n m hnm
  exact Finset.filter_subset_filter (fun i => u i ≤ T) (Finset.range_mono hnm)

theorem stableLevyCountableCompactGrid_contains (u : ℕ → ℝ≥0) (T : ℝ≥0)
    (i n : ℕ) (hi : u i ≤ T) (hin : i < n) : i ∈ stableLevyCountableCompactGrid u T n := by
  simp only [stableLevyCountableCompactGrid,Finset.mem_filter,Finset.mem_range]
  exact ⟨hin,hi⟩

theorem stableLevyCountableCompactGrid_schedule_le (u : ℕ → ℝ≥0) (T : ℝ≥0) (n : ℕ)
    (j : Fin (stableLevyObservationCount (stableLevyCountableCompactGrid u T n) u+1)) :
    stableLevyObservationSchedule (stableLevyCountableCompactGrid u T n) u j ≤ T := by
  have hj := (stableLevyObservationOrder (stableLevyCountableCompactGrid u T n) u j).property
  change stableLevyObservationSchedule _ u j ∈ insert 0
    ((stableLevyCountableCompactGrid u T n).image u) at hj
  rcases Finset.mem_insert.mp hj with hzero | himage
  · rw [hzero]
    exact bot_le
  · rcases Finset.mem_image.mp himage with ⟨i,hi,he⟩
    rw [← he]
    exact (Finset.mem_filter.mp hi).2

end ProSto.Basics
