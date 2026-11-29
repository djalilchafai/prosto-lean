import ProSto.Basics.StableLevyProcessMarginalContinuity
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Uniform tightness of the actual stable one-time laws on every compact
time interval. This is not tightness of trajectory laws. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyProcessMarginal_continuous (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Continuous (stableLevyProcessMarginalProbability α p hα hα2 hp0 hp1) := by
  apply continuous_iff_seqContinuous.mpr
  intro u t hu
  exact stableLevyProcessMarginal_sequence_continuity α p hα hα2 hp0 hp1 u t hu

theorem stableLevyProcessMarginal_compact_time_tight (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℝ≥0) :
    IsTightMeasureSet {μ : Measure ℝ | ∃ t ∈ Icc (0 : ℝ≥0) T,
      μ = stableLevyProcessMarginal α p hα hα2 hp0 hp1 t} := by
  let F := stableLevyProcessMarginalProbability α p hα hα2 hp0 hp1
  have hc : IsCompact (F '' Icc 0 T) := isCompact_Icc.image
    (stableLevyProcessMarginal_continuous α p hα hα2 hp0 hp1)
  have ht := isTightMeasureSet_of_isCompact_closure (hc.isClosed.closure_eq ▸ hc)
  convert ht using 1
  ext μ
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨F t,⟨t,ht,rfl⟩,rfl⟩
  · rintro ⟨ν,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,rfl⟩

end ProSto.Basics
