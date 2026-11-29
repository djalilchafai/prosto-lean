import ProSto.Martingales.ContinuousLocalStrictPartitionGrid
import ProSto.Brownian.PartitionIncrementUniformContinuity
import ProSto.Brownian.BmvarUniformPartitions

/-! Deterministic finite variation of a difference of increasing clocks,
with the resulting zero uniform-partition quadratic limit. No finite-
variation or quadratic-limit contract is assumed for these clock paths. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

lemma continuousLocal_increasingDifference_variation_bound
    (a c : ℝ≥0 → ℝ) (ha : Monotone a) (hc : Monotone c) {T : ℝ≥0}
    (δ : IntervalPartition 0 (T : ℝ)) :
    (∑ i ∈ Finset.range δ.numSteps,
      |(a (δ.point (i+1)).toNNReal-c (δ.point (i+1)).toNNReal)-
        (a (δ.point i).toNNReal-c (δ.point i).toNNReal)|) ≤
      (a T-a 0)+(c T-c 0) := by
  have he : (∑ i ∈ Finset.range δ.numSteps,
      ((a (δ.point (i+1)).toNNReal-a (δ.point i).toNNReal)+
        (c (δ.point (i+1)).toNNReal-c (δ.point i).toNNReal)))=(a T-a 0)+(c T-c 0) := by
    rw [Finset.sum_add_distrib,
      Finset.sum_range_sub (fun i => a (δ.point i).toNNReal) δ.numSteps,
      Finset.sum_range_sub (fun i => c (δ.point i).toNNReal) δ.numSteps,δ.point_last,δ.point_zero]
    simp
  rw [← he]
  apply Finset.sum_le_sum
  intro i hi
  have htime : (δ.point i).toNNReal ≤ (δ.point (i+1)).toNNReal :=
    Real.toNNReal_mono (δ.strict_mono i (Finset.mem_range.mp hi)).le
  exact abs_le.mpr ⟨by linarith [ha htime,hc htime],by linarith [ha htime,hc htime]⟩

 theorem continuousLocal_increasingDifference_uniform_quadratic_zero
    (a c : ℝ≥0 → ℝ) (hac : Continuous a) (hcc : Continuous c)
    (ha : Monotone a) (hc : Monotone c) (T : ℝ≥0) (hT : 0<(T : ℝ)) :
    Tendsto (fun n => brownianPartitionQuadraticVariation
      (fun r (_ : Unit) => a r.toNNReal-c r.toNNReal) (bmvarUniformPartition 0 (T : ℝ) hT n) ())
      atTop (𝓝 0) := by
  let δ := bmvarUniformPartition 0 (T : ℝ) hT
  let f : ℝ → ℝ := fun r => a r.toNNReal-c r.toNNReal
  let Q (n : ℕ) := maxPartitionIncrement f (fun k i => (δ k).point i)
    (fun k i => (δ k).point (i+1)) (fun k => (δ k).numSteps) (fun k => (δ k).numSteps_pos) n
  have hf : ContinuousOn f (Icc 0 (T : ℝ)) := by
    have hN : Continuous (fun r : ℝ => r.toNNReal) := by fun_prop
    exact ((hac.comp hN).sub (hcc.comp hN)).continuousOn
  have hq : Tendsto Q atTop (𝓝 0) :=
    maxPartitionIncrement_tendsto_zero_of_continuousOn_Icc hT.le f hf _ _ _ _ _
      (bmvarUniformPartition_mesh_tendsto 0 (T : ℝ) hT)
      (fun k i hi => (δ k).point_in_interval i hi.le)
      (fun k i hi => (δ k).point_in_interval (i+1) (by omega))
      (fun k i hi => ((δ k).strict_mono i hi).le)
      (fun k i hi => Finset.le_sup' (fun j => (δ k).point (j+1)-(δ k).point j) (Finset.mem_range.mpr hi))
  have hbound (n : ℕ) : brownianPartitionQuadraticVariation
      (fun r (_ : Unit) => a r.toNNReal-c r.toNNReal) (δ n) () ≤ Q n*((a T-a 0)+(c T-c 0)) := by
    have hQpos : 0 ≤ Q n := (abs_nonneg (f ((δ n).point 1)-f ((δ n).point 0))).trans
      (Finset.le_sup' (fun i => |f ((δ n).point (i+1))-f ((δ n).point i)|)
        (Finset.mem_range.mpr (δ n).numSteps_pos))
    calc
      _ ≤ ∑ i ∈ Finset.range (δ n).numSteps,
          Q n*|(a ((δ n).point (i+1)).toNNReal-c ((δ n).point (i+1)).toNNReal)-
            (a ((δ n).point i).toNNReal-c ((δ n).point i).toNNReal)| := by
        unfold brownianPartitionQuadraticVariation
        apply Finset.sum_le_sum
        intro i hi
        have hh : |f ((δ n).point (i+1))-f ((δ n).point i)| ≤ Q n := Finset.le_sup'
          (fun j => |f ((δ n).point (j+1))-f ((δ n).point j)|) hi
        dsimp [f] at hh
        nlinarith [abs_nonneg ((a ((δ n).point (i+1)).toNNReal-c ((δ n).point (i+1)).toNNReal)-
          (a ((δ n).point i).toNNReal-c ((δ n).point i).toNNReal))]
      _ = Q n*(∑ i ∈ Finset.range (δ n).numSteps,
          |(a ((δ n).point (i+1)).toNNReal-c ((δ n).point (i+1)).toNNReal)-
            (a ((δ n).point i).toNNReal-c ((δ n).point i).toNNReal)|) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (continuousLocal_increasingDifference_variation_bound a c ha hc (δ n)) hQpos
  exact squeeze_zero (fun n => Finset.sum_nonneg (fun i hi => sq_nonneg _)) hbound
    (by simpa only [zero_mul] using hq.mul_const ((a T-a 0)+(c T-c 0)))

end
end ProSto.Martingales
