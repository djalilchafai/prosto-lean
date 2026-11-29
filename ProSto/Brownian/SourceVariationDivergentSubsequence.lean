import ProSto.Brownian.BmvarSourceQuadraticLimit
import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! Divergence of the total variation along a subsequence of any prescribed
mesh-null sequence of partitions, `ch-brownien.tex` lines 574–577. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- For every deterministic sequence of partitions whose meshes tend to zero,
one deterministic subsequence makes the sums of absolute Brownian increments
tend almost surely to positive infinity. -/
theorem brownian_variation_divergent_subsequence_of_mesh_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (δ : ℕ → IntervalPartition u v) (hmesh : Tendsto (fun n => intervalPartitionMesh (δ n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      Tendsto (fun k => brownianPartitionVariation (fun t => B t.toNNReal) (δ (φ k)) ω)
        atTop atTop := by
  let X := fun (t : ℝ) ω => B t.toNNReal ω
  have hprob : TendstoInMeasure P (fun n => brownianPartitionQuadraticVariation X (δ n))
      atTop (fun _ => v - u) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (bmvar_source_quadratic_limit hB hu δ hmesh).2
  obtain ⟨φ, hφ, hquad⟩ := hprob.exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  let D := fun k => δ (φ k)
  have hmesh' : Tendsto (fun k => intervalPartitionMesh (D k)) atTop (𝓝 0) :=
    hmesh.comp hφ.tendsto_atTop
  filter_upwards [hquad, hB.cont] with ω hq hc
  let M := maxPartitionIncrement (fun t => X t ω)
    (fun k i => (D k).point i) (fun k i => (D k).point (i+1))
    (fun k => (D k).numSteps) (fun k => (D k).numSteps_pos)
  have hM : Tendsto M atTop (𝓝 0) := by
    have hcont : ContinuousOn (fun t => X t ω) (Icc u v) :=
      (hc.comp (by fun_prop : Continuous Real.toNNReal)).continuousOn
    apply maxPartitionIncrement_tendsto_zero_of_continuousOn_Icc huv.le _ hcont _ _ _ _
      (fun k => intervalPartitionMesh (D k)) hmesh'
    · exact fun k i hi => (D k).point_in_interval i hi.le
    · exact fun k i hi => (D k).point_in_interval (i+1) hi
    · exact fun k i hi => ((D k).strict_mono i hi).le
    · exact fun k i hi => (D k).step_le_mesh i hi
  have hmax (k i : ℕ) (hi : i ∈ Finset.range (D k).numSteps) :
      |X ((D k).point (i+1)) ω - X ((D k).point i) ω| ≤ M k :=
    Finset.le_sup' (fun j => |X ((D k).point (j+1)) ω - X ((D k).point j) ω|) hi
  apply variation_tendsto_top_of_quadratic_limit_and_maximum_tendsto_zero
    (fun k => brownianPartitionQuadraticVariation X (D k) ω) _ M (v-u)
    (sub_pos.mpr huv) hq hM
  · intro k
    exact (abs_nonneg _).trans (hmax k 0 (Finset.mem_range.mpr (D k).numSteps_pos))
  · intro k
    unfold brownianPartitionQuadraticVariation brownianPartitionVariation
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hmax k i hi) (abs_nonneg _)

/-- The same deterministic extraction for a one-dimensional process satisfying
the French Brownian definition on its original probability space. -/
theorem IsFrenchSourceBrownian.variation_divergent_subsequence
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (δ : ℕ → IntervalPartition u v) (hmesh : Tendsto (fun n => intervalPartitionMesh (δ n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      Tendsto (fun k => brownianPartitionVariation (fun t ω => B t.toNNReal ω 0) (δ (φ k)) ω)
        atTop atTop :=
  brownian_variation_divergent_subsequence_of_mesh_tendsto_zero
    (hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0) hu huv δ hmesh

end ProSto.Brownian
