import ProSto.Basics.StableLevyFiniteOttavianiBound
import ProSto.Basics.StableLevyFiniteGridStableSumLaws
import ProSto.Basics.StableLevyMarginalUniformTails

/-! Uniform finite-grid maximum tails for actual stable increments,
derived without moments from compact semigroup tails and Ottaviani's
first-exit estimate. No path tightness/maximal contract is a premise. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevy_finite_grid_uniform_maximum_tails (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ) (u : Fin (k+1) → ℝ≥0), Monotone u → u (Fin.last k) ≤ T →
      ∀ N : ℕ, (stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1
        (stableLevyFiniteGridDuration u)).real
        {z : ℕ → ℝ | ∃ j, j ≤ N ∧ B < |stableLevyPartialSum (fun i (z : ℕ → ℝ) => z i) j z|} ≤ ε := by
  obtain ⟨R,hR,hRtail⟩ := stableLevy_marginal_uniform_tails α p hα hα2 hp0 hp1 T (1/2) (by norm_num)
  obtain ⟨A,hA,hAtail⟩ := stableLevy_marginal_uniform_tails α p hα hα2 hp0 hp1 T (ε/2) (half_pos hε)
  refine ⟨A+R,add_pos hA hR,fun k u hu hT N => ?_⟩
  let d := stableLevyFiniteGridDuration u
  let P := stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1 d
  have htail (j : ℕ) (hj : j ≤ N) :
      P.real {z : ℕ → ℝ | R < |∑ i ∈ Finset.Ico j N, z i|} ≤ (1/2 : ℝ) := by
    have hl := stableLevyIndependentIncrementSequenceLaw_sum α p hα hα2 hp0 hp1 d (Finset.Ico j N)
    rw [hl.measureReal_eq (measurableSet_lt measurable_const measurable_abs)]
    exact hRtail _ ((stableLevyFiniteGridDuration_future_le u hu j N).trans hT)
  have hb := stableLevy_finite_ottaviani_bound P (fun i (z : ℕ → ℝ) => z i)
    (fun i => measurable_pi_apply i)
    (stableLevyIndependentIncrementSequenceLaw_independent α p hα hα2 hp0 hp1 d) N A R (1/2) htail
  have hterminal : P.real {z : ℕ → ℝ | A < |stableLevyPartialSum (fun i (z : ℕ → ℝ) => z i) N z|} ≤ ε/2 := by
    have hl := stableLevyIndependentIncrementSequenceLaw_sum α p hα hα2 hp0 hp1 d (Finset.range N)
    change P.real {z : ℕ → ℝ | A < |∑ i ∈ Finset.range N, z i|} ≤ ε/2
    rw [hl.measureReal_eq (measurableSet_lt measurable_const measurable_abs)]
    exact hAtail _ ((stableLevyFiniteGridDuration_prefix_le u hu N).trans hT)
  change P.real {z : ℕ → ℝ | ∃ j, j ≤ N ∧ A+R < |stableLevyPartialSum (fun i (z : ℕ → ℝ) => z i) j z|} ≤ ε
  linarith

end ProSto.Basics
