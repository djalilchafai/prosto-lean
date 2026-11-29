import ProSto.Basics.StableLevySeriesProcessModel
import ProSto.Basics.StableLevyJ1UniformConvergence
import ProSto.Basics.StableLevyJ1FiniteHorizonPaths

/-! The actual coupled finite-band approximations converge uniformly on
compacts, hence in the genuine finite-horizon J1 metric, to the constructed
series process. This is not the original random-walk trajectory limit. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics
attribute [local instance] Classical.propDecidable

def stableLevySeriesTruncation (α p : ℝ) (N : ℕ) (t : ℝ≥0) (ω : StableLevySeriesProcessSample) : ℝ :=
  stableLevyLargeJumpProcess α p (1/2) ω.1 t+stableLevySmallJumpPartialSum α p N ω.2 t

theorem stableLevySmallJumpPartialSum_isCadlag (α p : ℝ) (N : ℕ) (z : StableLevyBandSeriesSample) :
    IsCadlag (fun t => stableLevySmallJumpPartialSum α p N z t) := by
  by_cases hz : stableLevyBandSeriesGood α p z
  · have hs (I : Finset ℕ) : IsCadlag (fun t => ∑ j ∈ I,stableLevyDyadicBandProcess α p j z t) := by
      induction I using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (IsCadlag.const : IsCadlag (fun _ : ℝ≥0 => (0 : ℝ)))
      | @insert j I hj ih =>
        simp only [Finset.sum_insert hj]
        exact (stableLevyDyadicBandProcess_isCadlag α p j z).continuous_comp₂ ih continuous_add
    simpa only [stableLevySmallJumpPartialSum,ite_eq_left hz] using hs (Finset.range N)
  · simpa only [stableLevySmallJumpPartialSum,ite_eq_right hz] using (IsCadlag.const : IsCadlag (fun _ : ℝ≥0 => (0 : ℝ)))

theorem stableLevySeriesTruncation_isCadlag (α p : ℝ) (N : ℕ) (ω : StableLevySeriesProcessSample) :
    IsCadlag (fun t => stableLevySeriesTruncation α p N t ω) :=
  (stableLevyLargeJumpProcess_isCadlag α p (1/2) ω.1).continuous_comp₂
    (stableLevySmallJumpPartialSum_isCadlag α p N ω.2) continuous_add

theorem stableLevySeriesTruncation_uniform_compact (α p : ℝ) (hα2 : α < 2)
    (ω : StableLevySeriesProcessSample) (T : ℝ≥0) :
    TendstoUniformlyOn (fun N t => stableLevySeriesTruncation α p N t ω)
      (fun t => stableLevySeriesProcess α p t ω) atTop (Iic T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (stableLevySmallJumpPartialSum_uniform_compact α p hα2 ω.2 T)) ε hε] with N hN
  intro t ht
  simpa only [stableLevySeriesTruncation,stableLevySeriesProcess,Real.dist_eq,add_sub_add_left_eq_sub] using hN t ht

def stableLevySeriesJ1Trajectory (α p : ℝ) (hα2 : α < 2) (T : ℝ≥0) (ω : StableLevySeriesProcessSample) : StableLevyJ1Path :=
  ⟨(fun t => stableLevySeriesProcess α p t ω) ∘ stableLevyJ1ScaledTime T,
    stableLevy_isCadlag_scaled_time (stableLevySeriesProcess_isCadlag α p hα2 ω) T⟩

def stableLevySeriesTruncationJ1Trajectory (α p : ℝ) (N : ℕ) (T : ℝ≥0) (ω : StableLevySeriesProcessSample) : StableLevyJ1Path :=
  ⟨(fun t => stableLevySeriesTruncation α p N t ω) ∘ stableLevyJ1ScaledTime T,
    stableLevy_isCadlag_scaled_time (stableLevySeriesTruncation_isCadlag α p N ω) T⟩

theorem stableLevySeriesTruncation_J1_tendsto (α p : ℝ) (hα2 : α < 2)
    (ω : StableLevySeriesProcessSample) (T : ℝ≥0) :
    Tendsto (fun N => stableLevySeriesTruncationJ1Trajectory α p N T ω) atTop (𝓝 (stableLevySeriesJ1Trajectory α p hα2 T ω)) := by
  apply stableLevyJ1Path_tendsto_of_uniform
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (stableLevySeriesTruncation_uniform_compact α p hα2 ω T)) ε hε] with N hN
  intro t
  have ht : stableLevyJ1ScaledTime T t ≤ T := by
    apply NNReal.coe_le_coe.mp
    change (T : ℝ)*(t : ℝ) ≤ (T : ℝ)
    exact mul_le_of_le_one_right T.property t.property.2
  exact hN (stableLevyJ1ScaledTime T t) ht

end ProSto.Basics
