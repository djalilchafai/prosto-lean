import ProSto.Brownian.BmvarUniformPartitions
import ProSto.Brownian.BmvarSourceMeshLimit

/-! Both active conclusions of bmvar, ch-brownien.tex:482–561. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem bmvar_source_infinite_variation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) :
    ∀ᵐ ω ∂P, ∀ C : ℝ, ∃ δ : IntervalPartition u v,
      C ≤ brownianPartitionVariation (fun t => B t.toNNReal) δ ω := by
  have hc : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ => B t.toNNReal ω) (Icc u v) := by
    filter_upwards [hB.cont] with ω hω
    exact (hω.comp (by fun_prop)).continuousOn
  exact brownian_partition_variation_unbounded_ae_of_quadratic_variation
    hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure (fun t => B t.toNNReal)
    u v huv (bmvarUniformPartition u v huv)
    (fun n m => bmvar_partition_increment_independent hB _ m)
    (fun n i _ => bmvar_partition_increment_law hB _ hu i)
    (bmvarUniformPartition_mesh_tendsto u v huv) hc

theorem bmvar_full_source_theorem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) :
    (Tendsto (fun δ : IntervalPartition u v => eLpNorm
      (fun ω => brownianPartitionQuadraticVariation (fun t => B t.toNNReal) δ ω-(v-u)) 2 P)
      (Filter.comap intervalPartitionMesh (𝓝 0)) (𝓝 0)) ∧
    (TendstoInMeasure P
      (fun δ : IntervalPartition u v => brownianPartitionQuadraticVariation (fun t => B t.toNNReal) δ)
      (Filter.comap intervalPartitionMesh (𝓝 0)) (fun _ => v-u)) ∧
    (∀ᵐ ω ∂P, ∀ C : ℝ, ∃ δ : IntervalPartition u v,
      C ≤ brownianPartitionVariation (fun t => B t.toNNReal) δ ω) := by
  refine ⟨bmvar_source_quadratic_mesh_limit hB hu, ?_, bmvar_source_infinite_variation hB u v hu huv⟩
  exact tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (bmvar_source_quadratic_mesh_limit hB hu)

end ProSto.Brownian
