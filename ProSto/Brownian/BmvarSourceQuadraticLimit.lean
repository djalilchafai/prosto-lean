import ProSto.Brownian.BmvarSourcePartitionLaws

/-! The source L2 limit for arbitrary sequences of strict subdivisions,
with all Gaussian independence and integrability inputs derived. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem IntervalPartition.step_sum {u v : ℝ} (δ : IntervalPartition u v) :
    (∑ i ∈ Finset.range δ.numSteps, (δ.point (i+1)-δ.point i)) = v-u := by
  have hs (n : ℕ) : (∑ i ∈ Finset.range n, (δ.point (i+1)-δ.point i)) = δ.point n-δ.point 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  simpa only [δ.point_last, δ.point_zero] using hs δ.numSteps

theorem IntervalPartition.step_le_mesh {u v : ℝ} (δ : IntervalPartition u v)
    (i : ℕ) (hi : i < δ.numSteps) : δ.point (i+1)-δ.point i ≤ intervalPartitionMesh δ :=
  Finset.le_sup' (fun j => δ.point (j+1)-δ.point j) (Finset.mem_range.mpr hi)

theorem bmvar_source_quadratic_limit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {u v : ℝ} (hu : 0 ≤ u) (δ : ℕ → IntervalPartition u v)
    (hmesh : Tendsto (fun n => intervalPartitionMesh (δ n)) atTop (𝓝 0)) :
    (∀ n, MemLp (fun ω => brownianPartitionQuadraticVariation (fun t => B t.toNNReal) (δ n) ω-(v-u)) 2 P) ∧
    Tendsto (fun n => eLpNorm
      (fun ω => brownianPartitionQuadraticVariation (fun t => B t.toNNReal) (δ n) ω-(v-u)) 2 P)
      atTop (𝓝 0) := by
  let X := fun n i ω => B ((δ n).point (i+1)).toNNReal ω-B ((δ n).point i).toNNReal ω
  let dt := fun n i => (δ n).point (i+1)-(δ n).point i
  have hp : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hi (n m : ℕ) : iIndepFun (fun i : Fin m => X n i) P :=
    bmvar_partition_increment_independent hB (δ n) m
  have hl (n i : ℕ) (_hi : i ∈ Finset.range (δ n).numSteps) :
      HasLaw (X n i) (gaussianReal 0 (dt n i).toNNReal) P :=
    bmvar_partition_increment_law hB (δ n) hu i
  have hm (n : ℕ) := quadratic_variation_error_memLp_two (X n) (dt n) (δ n).numSteps hp (hi n) (hl n) u v
  refine ⟨hm, ?_⟩
  exact quadratic_variation_error_eLpNorm_tendsto hp X dt (fun n => (δ n).numSteps) u v
    (fun n => intervalPartitionMesh (δ n)) hi
    (fun n i hi => ((δ n).strict_mono i (Finset.mem_range.mp hi)).le |> sub_nonneg.mpr)
    hl (fun n => (δ n).step_sum)
    (fun n i hi => (δ n).step_le_mesh i (Finset.mem_range.mp hi)) hmesh hm

end ProSto.Brownian
