import ProSto.Basics.StableLevyFiniteGridDurationBounds
import ProSto.Basics.StableLevyFiniteIncrementLaws
import ProSto.Basics.StableLevyPartialSumFiltration

/-! Every actual prefix and future sum on a stable finite-grid model has
the law at its actual summed duration. All such durations stay inside the
grid horizon, including zero blocks and indices after the terminal point. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyIndependentIncrementSequenceLaw_sum (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d : ℕ → ℝ≥0) (s : Finset ℕ) :
    HasLaw (fun z : ℕ → ℝ => ∑ i ∈ s, z i)
      (stableLevyProcessMarginal α p hα hα2 hp0 hp1 (∑ i ∈ s, d i))
      (stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1 d) :=
  stableLevy_independent_finset_sum_hasLaw _ (fun i (z : ℕ → ℝ) => z i)
    (fun i => measurable_pi_apply i)
    (stableLevyIndependentIncrementSequenceLaw_independent α p hα hα2 hp0 hp1 d)
    α p hα hα2 hp0 hp1 d (stableLevyIndependentIncrementSequenceLaw_eval α p hα hα2 hp0 hp1 d) s

theorem stableLevyFiniteGridDuration_future_le {k : ℕ} (u : Fin (k+1) → ℝ≥0)
    (hu : Monotone u) (j N : ℕ) :
    (∑ i ∈ Finset.Ico j N, stableLevyFiniteGridDuration u i) ≤ u (Fin.last k) := by
  have hsub : Finset.Ico j N ⊆ Finset.range N := by
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => (bot_le : (0 : ℝ≥0) ≤ stableLevyFiniteGridDuration u i))
  exact hh.trans (stableLevyFiniteGridDuration_prefix_le u hu N)

end ProSto.Basics
