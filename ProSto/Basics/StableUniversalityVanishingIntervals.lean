import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! A necessary weak-limit condition, derived from Portmanteau: positive
probability cannot remain in shrinking intervals whose centres converge if
the limit is atomless. No target law/tightness is assumed for an original walk. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

lemma stableUniversality_no_converging_concentration
    (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    [NullSingletonClass (ν : Measure ℝ)]
    (hμ : Tendsto μ atTop (𝓝 ν)) (c r : ℕ → ℝ) (a : ℝ)
    (hc : Tendsto c atTop (𝓝 a)) (hr : Tendsto r atTop (𝓝 0))
    {δ : ℝ} (hδ : 0<δ)
    (hm : ∀ᶠ n in atTop, ENNReal.ofReal δ≤(μ n : Measure ℝ) (Icc (c n-r n) (c n+r n))) : False := by
  have hε := (tendsto_measure_Icc (ν : Measure ℝ) a).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨m,hmε⟩ := (hε.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).exists
  let ε : ℝ := 1/((m : ℝ)+1)
  have hepos : 0<ε := by dsimp [ε];positivity
  have hfront : (ν : Measure ℝ) (frontier (Icc (a-ε) (a+ε)))=0 := by
    rw [frontier_Icc (by linarith)]
    exact (Set.toFinite ({a-ε,a+ε} : Set ℝ)).measure_zero (ν : Measure ℝ)
  have hset := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ hfront
  have hevent : ∀ᶠ n in atTop, ENNReal.ofReal δ≤(μ n : Measure ℝ) (Icc (a-ε) (a+ε)) := by
    filter_upwards [hm, hc.eventually (Metric.ball_mem_nhds a (by positivity : 0<ε/2)),
      hr.eventually (Metric.ball_mem_nhds 0 (by positivity : 0<ε/2))] with n hn hcn hrn
    apply hn.trans (measure_mono ?_)
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt] at hcn hrn
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hle := ge_of_tendsto hset hevent
  exact not_le_of_gt hmε hle

end ProSto.Basics
