import ProSto.Brownian.QuadraticVariationAlmostSurePartitionSubsequence
import ProSto.Brownian.PartitionIncrementUniformContinuity
import ProSto.Brownian.QuadraticVariationForcesInfiniteVariation
import ProSto.Brownian.VariationPartitionInequality

/-!
# Infinite variation from the quadratic-variation subsequence

Source: `ch-brownien.tex`, theorem `bmvar` (ii), proof lines 548–561.
This module assembles the source's selected partitions, Heine uniform
continuity, and the lower bound of total variation by the quadratic sum over
the maximum increment. The finite Gaussian increment assumptions are the
ones used to invoke the preceding quadratic-variation subsequence result. A
partition's point sequence is extended constantly after its last point; hence
the all-prefix independence premise adds only constant zero increments beyond
the finite partition used in the source.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Topology NNReal ENNReal

namespace ProSto.Brownian

/-- A finite strict subdivision of `[u,v]`, represented by its number of
steps and its time points. -/
structure IntervalPartition (u v : ℝ) where
  numSteps : ℕ
  numSteps_pos : 0 < numSteps
  point : ℕ → ℝ
  point_zero : point 0 = u
  point_last : point numSteps = v
  point_after_last : ∀ i, numSteps ≤ i → point i = v
  point_in_interval : ∀ i, i ≤ numSteps → point i ∈ Icc u v
  strict_mono : ∀ i, i < numSteps → point i < point (i + 1)

/-- Mesh of a finite interval partition. -/
def intervalPartitionMesh {u v : ℝ} (δ : IntervalPartition u v) : ℝ :=
  (Finset.range δ.numSteps).sup'
    ⟨0, Finset.mem_range.mpr δ.numSteps_pos⟩
    (fun i => δ.point (i + 1) - δ.point i)

/-- Sum of absolute Brownian increments over a finite partition. -/
def brownianPartitionVariation {u v : ℝ} (B : ℝ → Ω → ℝ)
    (δ : IntervalPartition u v) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range δ.numSteps,
    |B (δ.point (i + 1)) ω - B (δ.point i) ω|

/-- Sum of squared Brownian increments over a finite partition. -/
def brownianPartitionQuadraticVariation {u v : ℝ} (B : ℝ → Ω → ℝ)
    (δ : IntervalPartition u v) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range δ.numSteps,
    |B (δ.point (i + 1)) ω - B (δ.point i) ω| ^ 2

private theorem sum_adjacent_differences (point : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (point (i + 1) - point i)) = point n - point 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

private theorem intervalPartition_step_le_mesh {u v : ℝ}
    (δ : IntervalPartition u v) (i : ℕ) (hi : i < δ.numSteps) :
    δ.point (i + 1) - δ.point i ≤ intervalPartitionMesh δ := by
  exact Finset.le_sup'
    (fun j => δ.point (j + 1) - δ.point j) (Finset.mem_range.mpr hi)

private theorem intervalPartition_step_nonneg {u v : ℝ}
    (δ : IntervalPartition u v) (i : ℕ) (hi : i < δ.numSteps) :
    0 ≤ δ.point (i + 1) - δ.point i := by
  exact le_of_lt (sub_pos.mpr (δ.strict_mono i hi))

private theorem brownian_partition_quadratic_le_max_mul_variation
    {u v : ℝ} (B : ℝ → Ω → ℝ) (δ : IntervalPartition u v) (ω : Ω) :
    brownianPartitionQuadraticVariation B δ ω ≤
      maxPartitionIncrement (fun t => B t ω)
        (fun _ i => δ.point i) (fun _ i => δ.point (i + 1))
        (fun _ => δ.numSteps) (fun _ => δ.numSteps_pos) 0 *
      brownianPartitionVariation B δ ω := by
  let increments : ℕ → ℝ := fun i =>
    B (δ.point (i + 1)) ω - B (δ.point i) ω
  let maximum := maxPartitionIncrement (fun t => B t ω)
      (fun _ i => δ.point i) (fun _ i => δ.point (i + 1))
      (fun _ => δ.numSteps) (fun _ => δ.numSteps_pos) 0
  have hMaximumNonneg : 0 ≤ maximum := by
    have hzero : 0 ∈ Finset.range δ.numSteps :=
      Finset.mem_range.mpr δ.numSteps_pos
    have hle := Finset.le_sup' (fun i => |increments i|) hzero
    exact (abs_nonneg _).trans (by simpa [maximum, maxPartitionIncrement,
      increments] using hle)
  have hBound : ∀ i ∈ Finset.range δ.numSteps, |increments i| ≤ maximum := by
    intro i hi
    simpa [maximum, maxPartitionIncrement, increments] using
      Finset.le_sup' (fun j => |increments j|) hi
  by_cases hPositive : 0 < maximum
  · have hDivision := sum_abs_ge_sum_sq_div_of_bound
      (Finset.range δ.numSteps) increments hPositive hBound
    have hMultiply := (div_le_iff₀ hPositive).1 hDivision
    have hCalc :
        (Finset.sum (Finset.range δ.numSteps) (fun i => |increments i| ^ 2)) ≤
          maximum * (Finset.sum (Finset.range δ.numSteps) (fun i => |increments i|)) := by
      nlinarith [hMultiply]
    simpa [brownianPartitionQuadraticVariation, brownianPartitionVariation,
      increments, maximum] using hCalc
  · have hMaximumZero : maximum = 0 :=
      le_antisymm (le_of_not_gt hPositive) hMaximumNonneg
    have hEachZero : ∀ i ∈ Finset.range δ.numSteps, increments i = 0 := by
      intro i hi
      have h := hBound i hi
      have habs : |increments i| = 0 :=
        le_antisymm (by simpa [hMaximumZero] using h) (abs_nonneg _)
      exact abs_eq_zero.mp habs
    rw [show brownianPartitionQuadraticVariation B δ ω = 0 by
      unfold brownianPartitionQuadraticVariation
      apply Finset.sum_eq_zero
      intro i hi
      simp [increments, hEachZero i hi]]
    change 0 ≤ maximum * brownianPartitionVariation B δ ω
    rw [hMaximumZero]
    simp

/-- Given a sequence of subdivisions for which the source's a.s. quadratic
variation limit was obtained from `bmvar` (i), Brownian path continuity makes
the largest increment tend to zero. The variation sums along that subsequence
are unbounded, so the supremum over all finite subdivisions is infinite. -/
theorem brownian_partition_variation_unbounded_ae_of_quadratic_variation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hProbability : IsProbabilityMeasure P)
    (B : ℝ → Ω → ℝ) (u v : ℝ) (huv : u < v)
    (partition : ℕ → IntervalPartition u v)
    (hIndependent : ∀ n m,
      iIndepFun (fun i : Fin m =>
        fun ω => B ((partition n).point (i.val + 1)) ω -
          B ((partition n).point i.val) ω) P)
    (hStepLaw : ∀ n i (_hi : i < (partition n).numSteps),
      HasLaw (fun ω => B ((partition n).point (i + 1)) ω -
        B ((partition n).point i) ω)
        (gaussianReal 0 ((partition n).point (i + 1) -
          (partition n).point i).toNNReal) P)
    (hMesh : Tendsto (fun n => intervalPartitionMesh (partition n))
      atTop (𝓝 0))
    (hContinuous : ∀ᵐ ω ∂P,
      ContinuousOn (fun t => B t ω) (Icc u v)) :
    ∀ᵐ ω ∂P, ∀ C : ℝ, ∃ δ : IntervalPartition u v,
      C ≤ brownianPartitionVariation B δ ω := by
  let steps : ℕ → ℕ := fun n => (partition n).numSteps
  let dt : ℕ → ℕ → ℝ := fun n i =>
    (partition n).point (i + 1) - (partition n).point i
  let increment : ℕ → ℕ → Ω → ℝ := fun n i ω =>
    B ((partition n).point (i + 1)) ω - B ((partition n).point i) ω
  have hSubsequence := exists_quadratic_variation_ae_subsequence
      hProbability increment dt steps u v
      (fun n => intervalPartitionMesh (partition n))
      hIndependent
      (fun n i hi => intervalPartition_step_nonneg (partition n) i
        (Finset.mem_range.mp hi))
      (fun n i hi => hStepLaw n i (Finset.mem_range.mp hi))
      (fun n => by
        change (∑ i ∈ Finset.range (partition n).numSteps,
          ((partition n).point (i + 1) - (partition n).point i)) = v - u
        calc
          _ = (partition n).point (partition n).numSteps -
              (partition n).point 0 := sum_adjacent_differences _ _
          _ = v - u := by
            rw [(partition n).point_last, (partition n).point_zero])
      (fun n i hi => intervalPartition_step_le_mesh (partition n) i
        (Finset.mem_range.mp hi))
      hMesh
  obtain ⟨subsequence, hStrict, hQuadratic, hSubmesh⟩ := hSubsequence
  let selected : ℕ → IntervalPartition u v := fun k => partition (subsequence k)
  let left : ℕ → ℕ → ℝ := fun k i => (selected k).point i
  let right : ℕ → ℕ → ℝ := fun k i => (selected k).point (i + 1)
  let numSteps : ℕ → ℕ := fun k => (selected k).numSteps
  have hSteps : ∀ k, 0 < numSteps k := fun k => (selected k).numSteps_pos
  have hLeft : ∀ k i, i < numSteps k → left k i ∈ Icc u v := by
    intro k i hi
    exact (selected k).point_in_interval i (Nat.le_of_lt hi)
  have hRight : ∀ k i, i < numSteps k → right k i ∈ Icc u v := by
    intro k i hi
    apply (selected k).point_in_interval (i + 1)
    simpa [numSteps] using Nat.succ_le_of_lt hi
  have hOrdered : ∀ k i, i < numSteps k → left k i ≤ right k i := by
    intro k i hi
    exact ((selected k).strict_mono i hi).le
  have hStepBound : ∀ k i, i < numSteps k →
      right k i - left k i ≤ intervalPartitionMesh (selected k) := by
    intro k i hi
    exact intervalPartition_step_le_mesh (selected k) i hi
  filter_upwards [hQuadratic, hContinuous] with ω hQ hC
  have hMaximum' : Tendsto
      (fun k => maxPartitionIncrement (fun t => B t ω) left right numSteps hSteps k)
      atTop (𝓝 0) := by
    exact maxPartitionIncrement_tendsto_zero_of_continuousOn_Icc (le_of_lt huv)
      (fun t => B t ω) hC left right numSteps hSteps
      (fun k => intervalPartitionMesh (selected k)) hSubmesh hLeft hRight
      hOrdered hStepBound
  have hQuadratic' : Tendsto
      (fun k => brownianPartitionQuadraticVariation B (selected k) ω)
      atTop (𝓝 (v - u)) := by
    simpa [brownianPartitionQuadraticVariation, selected, increment, steps] using hQ
  have hMaximumNonneg : ∀ k,
      0 ≤ maxPartitionIncrement (fun t => B t ω) left right numSteps hSteps k := by
    intro k
    have hzero : 0 ∈ Finset.range (numSteps k) :=
      Finset.mem_range.mpr (hSteps k)
    have hle := Finset.le_sup' (fun i =>
      |B (right k i) ω - B (left k i) ω|) hzero
    exact (abs_nonneg _).trans (by simpa [maxPartitionIncrement] using hle)
  have hVariation : Tendsto
      (fun k => brownianPartitionVariation B (selected k) ω) atTop atTop := by
    apply variation_tendsto_top_of_quadratic_limit_and_maximum_tendsto_zero
      (fun k => brownianPartitionQuadraticVariation B (selected k) ω)
      (fun k => brownianPartitionVariation B (selected k) ω)
      (fun k => maxPartitionIncrement (fun t => B t ω) left right numSteps hSteps k)
      (v - u)
      (sub_pos.mpr huv) hQuadratic' hMaximum' hMaximumNonneg
    intro k
    simpa [maxPartitionIncrement, left, right, numSteps] using
      brownian_partition_quadratic_le_max_mul_variation B (selected k) ω
  intro C
  obtain ⟨k, hk⟩ := (tendsto_atTop.1 hVariation C).exists
  exact ⟨selected k, hk⟩

end ProSto.Brownian
