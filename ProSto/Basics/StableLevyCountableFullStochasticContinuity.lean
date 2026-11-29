import ProSto.Basics.StableLevyCountableStochasticContinuity

/-! Full two-sided stochastic continuity of the constructed countable
model, with arbitrarily ordered/duplicated countable time coordinates. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCountableProcessLaw_gap_tail (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (i j : ℕ) (ε : ℝ) :
    (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ))
      {x | ε ≤ dist (x j) (x i)} =
    stableLevyProcessMarginal α p hα hα2 hp0 hp1 (max (u i) (u j)-min (u i) (u j))
      {x : ℝ | ε ≤ |x|} := by
  by_cases hij : u i ≤ u j
  · have hl := stableLevyCountableProcessLaw_sub α p hα hα2 hp0 hp1 u i j hij
    rw [max_eq_right hij,min_eq_left hij,← hl.map_eq,
      Measure.map_apply (by fun_prop) (isClosed_le continuous_const continuous_abs).measurableSet]
    congr 1
  · have hji := (not_le.mp hij).le
    have hl := stableLevyCountableProcessLaw_sub α p hα hα2 hp0 hp1 u j i hji
    rw [max_eq_left hji,min_eq_right hji,← hl.map_eq,
      Measure.map_apply (by fun_prop) (isClosed_le continuous_const continuous_abs).measurableSet]
    congr 1
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_preimage,Real.dist_eq,abs_sub_comm]

theorem stableLevyCountableProcessLaw_stochastic_continuity (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (i : ℕ) (j : ℕ → ℕ)
    (hu : Tendsto (fun n => u (j n)) atTop (𝓝 (u i))) :
    TendstoInMeasure (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ))
      (fun n x => x (j n)) atTop (fun x => x i) := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  have hd : Tendsto (fun n => max (u i) (u (j n))-min (u i) (u (j n))) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => u i) atTop (𝓝 (u i)) := tendsto_const_nhds
    have hh := (hc.max hu).sub (hc.min hu)
    simpa only [max_self,min_self,tsub_self] using hh
  have hh := stableLevyProcessMarginal_tail_zero α p hα hα2 hp0 hp1 _ hd ε hε
  apply hh.congr'
  exact Filter.Eventually.of_forall (fun n => (stableLevyCountableProcessLaw_gap_tail α p hα hα2 hp0 hp1 u i (j n) ε).symm)

end ProSto.Basics
