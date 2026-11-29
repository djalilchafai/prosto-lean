import ProSto.Basics.StableLevyCadlagScalarIncrementLaws

/-! Actual stochastic continuity at every real time of the constructed
càdlàg stable process, derived from its stationary increment laws. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCadlagProcess_gap_tail (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) (s t : ℝ≥0) (ε : ℝ) :
    (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ))
      {z | ε ≤ dist (stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 t z)
        (stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 s z)} =
      stableLevyProcessMarginal α p hα hα2 hp0 hp1 (max s t-min s t) {x : ℝ | ε ≤ |x|} := by
  by_cases hst : s ≤ t
  · have hl := stableLevyCadlagProcess_sub_hasLaw α p hα hα2 hp0 hp1 u hu0 hu s t hst
    rw [max_eq_right hst,min_eq_left hst,← hl.map_eq,
      Measure.map_apply (f := fun z : ℕ → ℝ => stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 t z-
        stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 s z)
      ((stableLevyCadlagProcess_measurable α p hα hα2 hp0 hp1 u hu0 hu t).sub
        (stableLevyCadlagProcess_measurable α p hα hα2 hp0 hp1 u hu0 hu s))
        (isClosed_le continuous_const continuous_abs).measurableSet]
    congr 1
  · have hts := (not_le.mp hst).le
    have hl := stableLevyCadlagProcess_sub_hasLaw α p hα hα2 hp0 hp1 u hu0 hu t s hts
    rw [max_eq_left hts,min_eq_right hts,← hl.map_eq,
      Measure.map_apply (f := fun z : ℕ → ℝ => stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 s z-
        stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 t z)
      ((stableLevyCadlagProcess_measurable α p hα hα2 hp0 hp1 u hu0 hu s).sub
        (stableLevyCadlagProcess_measurable α p hα hα2 hp0 hp1 u hu0 hu t))
        (isClosed_le continuous_const continuous_abs).measurableSet]
    congr 1
    ext z
    simp only [Set.mem_preimage,Set.mem_setOf_eq,Real.dist_eq,abs_sub_comm]

theorem stableLevyCadlagProcess_stochastic_continuity (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) (v : ℕ → ℝ≥0) (t : ℝ≥0)
    (hv : Tendsto v atTop (𝓝 t)) :
    TendstoInMeasure (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ))
      (fun n => stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (v n)) atTop
      (stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 t) := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  have hc : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
  have hgap : Tendsto (fun n => max t (v n)-min t (v n)) atTop (𝓝 0) := by
    simpa only [max_self,min_self,tsub_self] using (hc.max hv).sub (hc.min hv)
  have hh := stableLevyProcessMarginal_tail_zero α p hα hα2 hp0 hp1 _ hgap ε hε
  apply hh.congr'
  exact Filter.Eventually.of_forall (fun n =>
    (stableLevyCadlagProcess_gap_tail α p hα hα2 hp0 hp1 u hu0 hu t (v n) ε).symm)

end ProSto.Basics
