import ProSto.Basics.StableLevyCanonicalDenseTimes

/-! Actual right approximation sequences converge to the genuine
one-sided dense-time filter, including at time zero. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyDenseRightApprox_time_tendsto (u : ℕ → ℝ≥0) (hu : DenseRange u) (t : ℝ≥0) :
    Tendsto (fun n => u (stableLevyDenseRightApprox u hu t n)) atTop (𝓝 t) := by
  have hi : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ≥0)⁻¹) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one,one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hup := (tendsto_const_nhds (x := t)).add hi
  simp only [add_zero] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Filter.Eventually.of_forall (fun n => (stableLevyDenseRightApprox_bounds u hu t n).1.le))
    (Filter.Eventually.of_forall (fun n => (stableLevyDenseRightApprox_bounds u hu t n).2.le))

theorem stableLevyDenseRightApprox_tendsto_filter (u : ℕ → ℝ≥0) (hu : DenseRange u) (t : ℝ≥0) :
    Tendsto (stableLevyDenseRightApprox u hu t) atTop (stableLevyRightTimeFilter u t) := by
  change Tendsto (stableLevyDenseRightApprox u hu t) atTop (Filter.comap u (𝓝[Ioi t] t))
  apply tendsto_comap_iff.mpr
  exact tendsto_nhdsWithin_iff.mpr ⟨stableLevyDenseRightApprox_time_tendsto u hu t,
    Filter.Eventually.of_forall (fun n => (stableLevyDenseRightApprox_bounds u hu t n).1)⟩

end ProSto.Basics
