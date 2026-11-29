import ProSto.Basics.StableLevyFiniteGridIncrementModel

/-! Exact stopped-prefix reconstruction for the actual finite-grid
increment model, including all indices beyond the terminal grid point. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyCumulativeVector_prefix_sum {k : ℕ} (z : ℕ → ℝ) (j : Fin (k+1)) :
    stableLevyCumulativeVector (fun i : Fin k => z i.val) j =
      ∑ i ∈ Finset.range j.val, z i := by
  let f : Fin (k+1) → ℝ := fun j => ∑ i ∈ Finset.range j.val, z i
  have hd : (fun i : Fin k => f i.succ-f i.castSucc) = fun i => z i.val := by
    funext i
    dsimp [f]
    rw [Finset.sum_range_succ]
    ring
  rw [← hd,stableLevyCumulativeVector_telescope]
  simp only [f,Fin.val_zero,Finset.sum_range_zero,sub_zero]

theorem stableLevy_finite_grid_stopped_sum {k : ℕ} (z : ℕ → ℝ)
    (hz : ∀ i, k ≤ i → z i = 0) (n : ℕ) :
    (∑ j ∈ Finset.range n, z j) =
      stableLevyCumulativeVector (fun j : Fin k => z j.val)
        ⟨min n k,Nat.lt_succ_iff.mpr (Nat.min_le_right _ _)⟩ := by
  rw [stableLevyCumulativeVector_prefix_sum]
  change (∑ j ∈ Finset.range n, z j) = ∑ j ∈ Finset.range (min n k), z j
  by_cases hnk : n ≤ k
  · rw [min_eq_left hnk]
  · rw [min_eq_right (not_le.mp hnk).le]
    symm
    apply Finset.sum_subset (Finset.range_mono (not_le.mp hnk).le)
    intro j hj hjk
    exact hz j (by simpa only [Finset.mem_range,not_lt] using hjk)

theorem stableLevy_finite_grid_tail_zero_ae (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) :
    ∀ᵐ z ∂stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1 (stableLevyFiniteGridDuration u),
      ∀ i, k ≤ i → z i = 0 := by
  apply ae_all_iff.mpr
  intro i
  by_cases hi : k ≤ i
  · have hl := stableLevyIndependentIncrementSequenceLaw_eval α p hα hα2 hp0 hp1
      (stableLevyFiniteGridDuration u) i
    rw [stableLevyFiniteGridDuration,dite_eq_right (not_lt.mpr hi),stableLevyProcessMarginal_zero] at hl
    filter_upwards [hl.ae_eq_of_dirac] with z hz
    exact fun _ => hz
  · exact Filter.Eventually.of_forall (fun _ h => (hi h).elim)

end ProSto.Basics
