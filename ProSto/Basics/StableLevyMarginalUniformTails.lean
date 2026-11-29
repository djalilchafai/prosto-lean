import ProSto.Basics.StableLevyMarginalCompactTightness
import Mathlib.Analysis.Normed.Group.Bounded

/-! Uniform moment-free tail bounds for the actual stable semigroup on
compact time intervals, derived from its proved weak continuity/tightness. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_marginal_uniform_tails (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ≥0, t ≤ T →
      (stableLevyProcessMarginal α p hα hα2 hp0 hp1 t).real {x : ℝ | R < |x|} ≤ ε := by
  have ht := stableLevyProcessMarginal_compact_time_tight α p hα hα2 hp0 hp1 T
  obtain ⟨K,hK,hbound⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨R,hR,hRK⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨R,hR,fun t htT => ?_⟩
  have hKμ : stableLevyProcessMarginal α p hα hα2 hp0 hp1 t Kᶜ ≤ ENNReal.ofReal ε :=
    hbound _ ⟨t,⟨bot_le,htT⟩,rfl⟩
  have hsub : {x : ℝ | R < |x|} ⊆ Kᶜ := by
    intro x hx hxK
    exact (not_lt_of_ge (by simpa only [Real.norm_eq_abs] using hRK x hxK)) hx
  have hm := (measure_mono hsub).trans hKμ
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  simpa only [measureReal_def,ENNReal.toReal_ofReal hε.le] using hh

end ProSto.Basics
