import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Actual couplings bound the genuine Levy-Prokhorov metric. This
measure inequality uses only the explicit distance bad event, and will
transfer the proved original-clock approximation to weak trajectory laws. -/
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_coupled_levyProkhorovDist_le {Ω E : Type*}
    [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → E) (hX : Measurable X) (hY : Measurable Y)
    (r : ℝ) (hr : 0 < r) (hbad : P {ω | r < dist (X ω) (Y ω)} ≤ ENNReal.ofReal r) :
    levyProkhorovDist (P.map X) (P.map Y) ≤ r := by
  apply levyProkhorovDist_le_of_forall_le _ _ hr.le
  intro ε B hε hB
  have hsub : X ⁻¹' B ⊆ Y ⁻¹' thickening ε B ∪ {ω | r < dist (X ω) (Y ω)} := by
    intro ω hω
    by_cases hh : r < dist (X ω) (Y ω)
    · exact Or.inr hh
    · left
      exact mem_thickening_iff.mpr ⟨X ω,hω,by rw [dist_comm];exact (le_of_not_gt hh).trans_lt hε⟩
  rw [Measure.map_apply hX hB,Measure.map_apply hY isOpen_thickening.measurableSet]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (hbad.trans (ENNReal.ofReal_le_ofReal hε.le))))

theorem stableLevy_coupled_levyProkhorovDist_tendsto_zero {Ω E : Type*}
    [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ℕ → Measure Ω) [∀ n,IsProbabilityMeasure (P n)]
    (X Y : ℕ → Ω → E) (hX : ∀ n,Measurable (X n)) (hY : ∀ n,Measurable (Y n))
    (hbad : ∀ r : ℝ,0 < r → Tendsto (fun n => (P n) {ω | r < dist (X n ω) (Y n ω)}) atTop (𝓝 0)) :
    Tendsto (fun n => levyProkhorovDist ((P n).map (X n)) ((P n).map (Y n))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp := ENNReal.tendsto_nhds_zero.mp (hbad (ε/2) (by positivity))
    (ENNReal.ofReal (ε/2)) (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [hp] with n hn
  have hnLP : 0 ≤ levyProkhorovDist ((P n).map (X n)) ((P n).map (Y n)) := ENNReal.toReal_nonneg
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnLP]
  exact (stableLevy_coupled_levyProkhorovDist_le (P n) (X n) (Y n) (hX n) (hY n) _ (by positivity) hn).trans_lt (by linarith)

end ProSto.Basics
