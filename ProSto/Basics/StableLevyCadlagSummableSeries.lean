import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Order.Cadlag

/-! Deterministic locally summable bounds imply an actual cadlag series.
Both right continuity and left limits follow by dominated convergence for
series. The stochastic construction derives these bounds separately. -/
open Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_cadlag_tsum_of_compact_summable_bound (f : ℕ → ℝ≥0 → ℝ)
    (hf : ∀ j, IsCadlag (f j))
    (hb : ∀ T : ℝ≥0,∃ B : ℕ → ℝ,Summable B ∧ ∀ j t,t ≤ T → ‖f j t‖ ≤ B j) :
    IsCadlag (fun t => ∑' j,f j t) := by
  constructor
  · intro t
    obtain ⟨B,hB,hbound⟩ := hb (t+1)
    have hnear : ∀ᶠ s in 𝓝[Ioi t] t,s ≤ t+1 :=
      ((eventually_lt_nhds (show t < t+1 by simp)).mono (fun s hs => hs.le)).filter_mono nhdsWithin_le_nhds
    have hh := tendsto_tsum_of_dominated_convergence hB (fun j => (hf j).isRightContinuous t)
      (hnear.mono (fun s hs j => hbound j s hs))
    exact hh
  · intro t
    obtain ⟨B,hB,hbound⟩ := hb (t+1)
    have hnear : ∀ᶠ s in 𝓝[Iio t] t,s ≤ t+1 :=
      ((eventually_lt_nhds (show t < t+1 by simp)).mono (fun s hs => hs.le)).filter_mono nhdsWithin_le_nhds
    refine ⟨∑' j,(f j).leftLim t,?_⟩
    exact tendsto_tsum_of_dominated_convergence hB (fun j => (hf j).tendsto_nhdsLT_leftLim t)
      (hnear.mono (fun s hs j => hbound j s hs))

theorem stableLevy_compact_uniform_tsum_of_eventual_bound (f : ℕ → ℝ≥0 → ℝ)
    (B : ℕ → ℝ) (hB : Summable B) (T : ℝ≥0)
    (hb : ∀ᶠ j in atTop,∀ t : ℝ≥0,t ≤ T → ‖f j t‖ ≤ B j) :
    TendstoUniformlyOn (fun N t => ∑ j ∈ Finset.range N,f j t) (fun t => ∑' j,f j t) atTop (Iic T) :=
  tendstoUniformlyOn_tsum_nat_eventually hB hb

end ProSto.Basics
