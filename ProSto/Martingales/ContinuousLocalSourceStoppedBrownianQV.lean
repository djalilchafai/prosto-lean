import ProSto.Martingales.ContinuousLocalSourceFiniteBracketBoundary
import ProSto.Brownian.BmvarSourceMeshLimit

/-! The stopped-Brownian clock is also the limit of actual sums of squared
increments over arbitrary physical-time partitions. This identifies an actual
quadratic variation rather than only a compensated-square candidate. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

private def stoppedPartitionClock {T : ℝ≥0} (c : ℝ≥0) (δ : IntervalPartition 0 (T : ℝ))
    (i : ℕ) : ℝ≥0 := min (δ.point i).toNNReal c

private lemma stoppedPartitionClock_monotone {T : ℝ≥0} (c : ℝ≥0)
    (δ : IntervalPartition 0 (T : ℝ)) : Monotone (stoppedPartitionClock c δ) := by
  intro i j hij
  exact min_le_min_right c (Real.toNNReal_le_toNNReal (δ.point_monotone hij))

private lemma stoppedPartitionClock_step_le {T : ℝ≥0} (c : ℝ≥0)
    (δ : IntervalPartition 0 (T : ℝ)) (i : ℕ) :
    (stoppedPartitionClock c δ (i+1) : ℝ)-(stoppedPartitionClock c δ i : ℝ) ≤
      δ.point (i+1)-δ.point i := by
  have hi := δ.point_nonneg (by norm_num : (0 : ℝ) ≤ 0) i
  have hj := δ.point_nonneg (by norm_num : (0 : ℝ) ≤ 0) (i+1)
  have hij := δ.point_monotone (Nat.le_succ i)
  simp only [stoppedPartitionClock,NNReal.coe_min,Real.coe_toNNReal _ hi,Real.coe_toNNReal _ hj]
  by_cases hci : (c : ℝ) ≤ δ.point i
  · rw [min_eq_right hci,min_eq_right (hci.trans hij)]
    linarith
  · by_cases hjc : δ.point (i+1) ≤ (c : ℝ)
    · rw [min_eq_left hjc,min_eq_left (hij.trans hjc)]
    · rw [min_eq_left (le_of_not_ge hci),min_eq_right (le_of_not_ge hjc)]
      linarith

private lemma stoppedPartitionClock_length {T : ℝ≥0} (c : ℝ≥0)
    (δ : IntervalPartition 0 (T : ℝ)) :
    (∑ i ∈ Finset.range δ.numSteps, ((stoppedPartitionClock c δ (i+1) : ℝ)-
      (stoppedPartitionClock c δ i : ℝ))) = (min T c : ℝ≥0) := by
  have hs (n : ℕ) : (∑ i ∈ Finset.range n, ((stoppedPartitionClock c δ (i+1) : ℝ)-
      (stoppedPartitionClock c δ i : ℝ))) =
      (stoppedPartitionClock c δ n : ℝ)-(stoppedPartitionClock c δ 0 : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih];ring
  simpa only [stoppedPartitionClock,δ.point_last,δ.point_zero,Real.toNNReal_zero,
    Real.toNNReal_coe,min_eq_left (show (0 : ℝ≥0) ≤ c from bot_le),NNReal.coe_zero,sub_zero] using hs δ.numSteps

private lemma stoppedPartitionClock_increment_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {T : ℝ≥0} (c : ℝ≥0) (δ : IntervalPartition 0 (T : ℝ)) (i : ℕ) :
    HasLaw (fun ω => B (stoppedPartitionClock c δ (i+1)) ω-B (stoppedPartitionClock c δ i) ω)
      (gaussianReal 0 (((stoppedPartitionClock c δ (i+1) : ℝ)-
        (stoppedPartitionClock c δ i : ℝ)).toNNReal)) P := by
  have h := hB.toIsPreBrownianReal.hasLaw_sub (stoppedPartitionClock c δ (i+1))
    (stoppedPartitionClock c δ i)
  have hle := stoppedPartitionClock_monotone c δ (Nat.le_succ i)
  have he : nndist (stoppedPartitionClock c δ (i+1) : ℝ) (stoppedPartitionClock c δ i : ℝ)=
      (((stoppedPartitionClock c δ (i+1) : ℝ)-(stoppedPartitionClock c δ i : ℝ)).toNNReal) := by
    apply NNReal.eq
    simp only [coe_nndist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show
      (stoppedPartitionClock c δ i : ℝ) ≤ (stoppedPartitionClock c δ (i+1) : ℝ) from hle)),
      Real.coe_toNNReal _ (sub_nonneg.mpr (show
      (stoppedPartitionClock c δ i : ℝ) ≤ (stoppedPartitionClock c δ (i+1) : ℝ) from hle))]
  convert h using 1
  congr 1
  exact he.symm

lemma continuousSourceStoppedBrownian_QV_data {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (c T : ℝ≥0) (δ : IntervalPartition 0 (T : ℝ)) :
    MemLp (fun ω => brownianPartitionQuadraticVariation (fun r => B (min r.toNNReal c)) δ ω-
      (min T c : ℝ≥0)) 2 P ∧
    (∫ ω, (brownianPartitionQuadraticVariation (fun r => B (min r.toNNReal c)) δ ω-
      (min T c : ℝ≥0))^2 ∂P) ≤ 2*intervalPartitionMesh δ*(min T c : ℝ≥0) := by
  let X := fun i ω => B (stoppedPartitionClock c δ (i+1)) ω-B (stoppedPartitionClock c δ i) ω
  let dt := fun i => (stoppedPartitionClock c δ (i+1) : ℝ)-(stoppedPartitionClock c δ i : ℝ)
  have hp : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hi (m : ℕ) : iIndepFun (fun i : Fin m => X i) P :=
    hB.toIsPreBrownianReal.hasIndepIncrements m
      (fun i : Fin (m+1) => stoppedPartitionClock c δ i)
      (fun i j hij => stoppedPartitionClock_monotone c δ hij)
  have hn (i : ℕ) (_hi : i ∈ Finset.range δ.numSteps) : 0 ≤ dt i :=
    sub_nonneg.mpr (stoppedPartitionClock_monotone c δ (Nat.le_succ i))
  have hl (i : ℕ) (_hi : i ∈ Finset.range δ.numSteps) : HasLaw (X i) (gaussianReal 0 (dt i).toNNReal) P :=
    stoppedPartitionClock_increment_law hB c δ i
  have hlen : (∑ i ∈ Finset.range δ.numSteps, dt i) = (min T c : ℝ≥0)-(0 : ℝ) := by
    simpa only [sub_zero] using stoppedPartitionClock_length c δ
  have hb (i : ℕ) (hi : i ∈ Finset.range δ.numSteps) : dt i ≤ intervalPartitionMesh δ :=
    (stoppedPartitionClock_step_le c δ i).trans (δ.step_le_mesh i (Finset.mem_range.mp hi))
  constructor
  · simpa only [sub_zero,brownianPartitionQuadraticVariation,X,stoppedPartitionClock] using quadratic_variation_error_memLp_two X dt δ.numSteps hp hi hl 0 (min T c : ℝ≥0)
  · simpa only [sub_zero,brownianPartitionQuadraticVariation,X,stoppedPartitionClock] using quadratic_variation_centered_second_moment_bound X dt δ.numSteps
      hp hi hn hl 0 (min T c : ℝ≥0) (intervalPartitionMesh δ) hlen hb

end
end ProSto.Martingales
