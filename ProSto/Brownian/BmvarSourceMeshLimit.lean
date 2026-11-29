import ProSto.Brownian.BmvarSourceQuadraticLimit

/-! The full mesh limit over arbitrary subdivisions, not a fixed sequence. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem bmvar_source_quadratic_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {u v : ℝ} (hu : 0 ≤ u) (δ : IntervalPartition u v) :
    (∫ ω, (brownianPartitionQuadraticVariation (fun t => B t.toNNReal) δ ω-(v-u))^2 ∂P) ≤
      2*intervalPartitionMesh δ*(v-u) := by
  exact quadratic_variation_centered_second_moment_bound
    (fun i ω => B (δ.point (i+1)).toNNReal ω-B (δ.point i).toNNReal ω)
    (fun i => δ.point (i+1)-δ.point i) δ.numSteps
    hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
    (bmvar_partition_increment_independent hB δ)
    (fun i hi => sub_nonneg.mpr (δ.strict_mono i (Finset.mem_range.mp hi)).le)
    (fun i _ => bmvar_partition_increment_law hB δ hu i) u v (intervalPartitionMesh δ)
    δ.step_sum (fun i hi => δ.step_le_mesh i (Finset.mem_range.mp hi))

theorem bmvar_source_quadratic_mesh_limit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {u v : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun δ : IntervalPartition u v => eLpNorm
      (fun ω => brownianPartitionQuadraticVariation (fun t => B t.toNNReal) δ ω-(v-u)) 2 P)
      (Filter.comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
  let error := fun (δ : IntervalPartition u v) ω =>
    brownianPartitionQuadraticVariation (fun t => B t.toNNReal) δ ω-(v-u)
  have hm (δ : IntervalPartition u v) : MemLp (error δ) 2 P := by
    exact quadratic_variation_error_memLp_two
      (fun i ω => B (δ.point (i+1)).toNNReal ω-B (δ.point i).toNNReal ω)
      (fun i => δ.point (i+1)-δ.point i) δ.numSteps
      hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
      (bmvar_partition_increment_independent hB δ)
      (fun i _ => bmvar_partition_increment_law hB δ hu i) u v
  have ht : Tendsto (fun δ : IntervalPartition u v => ∫ ω, (error δ ω)^2 ∂P)
      (Filter.comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
    have hb : Tendsto (fun δ : IntervalPartition u v => 2*intervalPartitionMesh δ*(v-u))
        (Filter.comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
      have hx : Tendsto (intervalPartitionMesh (u := u) (v := v))
          (Filter.comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := tendsto_comap
      simpa only [mul_assoc, mul_zero, zero_mul] using (hx.mul_const (v-u)).const_mul 2
    exact squeeze_zero (fun δ => integral_nonneg (fun _ => sq_nonneg _))
      (bmvar_source_quadratic_bound hB hu) hb
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have he (δ : IntervalPartition u v) : lpNorm (error δ) 2 P =
      Real.sqrt (∫ ω, (error δ ω)^2 ∂P) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (hm δ).aestronglyMeasurable]
    simp [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, sq_abs]
  have hl : Tendsto (fun δ : IntervalPartition u v => lpNorm (error δ) 2 P)
      (Filter.comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
    simpa only [Function.comp_def, he, Real.sqrt_zero] using hs
  have ho := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl
  change Tendsto (fun δ => eLpNorm (error δ) 2 P) _ _
  simpa only [Function.comp_def, ofReal_lpNorm (hm _), ENNReal.ofReal_zero] using ho

end ProSto.Brownian
