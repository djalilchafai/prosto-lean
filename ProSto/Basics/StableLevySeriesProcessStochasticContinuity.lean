import ProSto.Basics.StableLevySeriesProcessScalarLaws

/-! Actual stochastic continuity of the independent-band series model,
derived from its stationary increment laws and the proved stable
semigroup's small-time tail limit. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevySeriesProcess_gap_tail (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s t : ℝ≥0) (ε : ℝ) :
    (stableLevySeriesProcessInput α p : Measure StableLevySeriesProcessSample)
      {z | ε ≤ dist (stableLevySeriesProcess α p t z)
        (stableLevySeriesProcess α p s z)} =
      stableLevyProcessMarginal α p hα hα2 hp0 hp1 (max s t-min s t) {x : ℝ | ε ≤ |x|} := by
  by_cases hst : s ≤ t
  · have hl := stableLevySeriesProcess_sub_hasLaw α p hα hα2 hp0 hp1 s t hst
    rw [max_eq_right hst,min_eq_left hst,← hl.map_eq,
      Measure.map_apply (f := fun z : StableLevySeriesProcessSample => stableLevySeriesProcess α p t z-
        stableLevySeriesProcess α p s z)
      ((stableLevySeriesProcess_measurable α p hα2 t).sub
        (stableLevySeriesProcess_measurable α p hα2 s))
        (isClosed_le continuous_const continuous_abs).measurableSet]
    congr 1
  · have hts := (not_le.mp hst).le
    have hl := stableLevySeriesProcess_sub_hasLaw α p hα hα2 hp0 hp1 t s hts
    rw [max_eq_left hts,min_eq_right hts,← hl.map_eq,
      Measure.map_apply (f := fun z : StableLevySeriesProcessSample => stableLevySeriesProcess α p s z-
        stableLevySeriesProcess α p t z)
      ((stableLevySeriesProcess_measurable α p hα2 s).sub
        (stableLevySeriesProcess_measurable α p hα2 t))
        (isClosed_le continuous_const continuous_abs).measurableSet]
    congr 1
    ext z
    simp only [Set.mem_preimage,Set.mem_setOf_eq,Real.dist_eq,abs_sub_comm]

theorem stableLevySeriesProcess_stochastic_continuity (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : ℕ → ℝ≥0) (t : ℝ≥0)
    (hv : Tendsto v atTop (𝓝 t)) :
    TendstoInMeasure (stableLevySeriesProcessInput α p : Measure StableLevySeriesProcessSample)
      (fun n => stableLevySeriesProcess α p (v n)) atTop
      (stableLevySeriesProcess α p t) := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  have hc : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
  have hgap : Tendsto (fun n => max t (v n)-min t (v n)) atTop (𝓝 0) := by
    simpa only [max_self,min_self,tsub_self] using (hc.max hv).sub (hc.min hv)
  have hh := stableLevyProcessMarginal_tail_zero α p hα hα2 hp0 hp1 _ hgap ε hε
  apply hh.congr'
  exact Filter.Eventually.of_forall (fun n =>
    (stableLevySeriesProcess_gap_tail α p hα hα2 hp0 hp1 t (v n) ε).symm)

end ProSto.Basics
