import ProSto.Brownian.QuadraticVariationInfiniteVariationAssembly
import ProSto.Martingales.ContinuousLocalSimpleLeftSumAlgebra
import ProSto.Martingales.ContinuousLocalGridEnergy

/-! Exact conversion of the source's real strict partitions into actual
NNReal grids. All after-last, zero and mesh properties are derived from the
printed partition data, without changing the finite stochastic sums. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

lemma continuousLocal_strictPartition_point_nonneg {T : ℝ≥0}
    (δ : IntervalPartition 0 (T : ℝ)) (i : ℕ) : 0 ≤ δ.point i := by
  by_cases hi : i ≤ δ.numSteps
  · exact (δ.point_in_interval i hi).1
  · rw [δ.point_after_last i (by omega)]
    exact T.prop

def continuousLocal_strictPartitionGrid {T : ℝ≥0}
    (δ : IntervalPartition 0 (T : ℝ)) (i : ℕ) : ℝ≥0 := (δ.point i).toNNReal

lemma continuousLocal_strictPartitionGrid_coe {T : ℝ≥0}
    (δ : IntervalPartition 0 (T : ℝ)) (i : ℕ) :
    (continuousLocal_strictPartitionGrid δ i : ℝ)=δ.point i :=
  Real.coe_toNNReal _ (continuousLocal_strictPartition_point_nonneg δ i)

lemma continuousLocal_strictPartitionGrid_mono {T : ℝ≥0}
    (δ : IntervalPartition 0 (T : ℝ)) : Monotone (continuousLocal_strictPartitionGrid δ) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i<δ.numSteps
  · exact Real.toNNReal_mono (δ.strict_mono i hi).le
  · simp [continuousLocal_strictPartitionGrid,δ.point_after_last i (by omega),
      δ.point_after_last (i+1) (by omega)]

lemma continuousLocal_strictPartitionGrid_zero {T : ℝ≥0}
    (δ : IntervalPartition 0 (T : ℝ)) : continuousLocal_strictPartitionGrid δ 0=0 := by
  simp [continuousLocal_strictPartitionGrid,δ.point_zero]

lemma continuousLocal_strictPartitionGrid_last {T : ℝ≥0}
    (δ : IntervalPartition 0 (T : ℝ)) : continuousLocal_strictPartitionGrid δ δ.numSteps=T := by
  simp [continuousLocal_strictPartitionGrid,δ.point_last]

lemma continuousLocal_strictPartitionGrid_step {T : ℝ≥0}
    (δ : IntervalPartition 0 (T : ℝ)) (i : ℕ) (hi : i<δ.numSteps) :
    (continuousLocal_strictPartitionGrid δ (i+1) : ℝ)-
      (continuousLocal_strictPartitionGrid δ i : ℝ) ≤ intervalPartitionMesh δ := by
  rw [continuousLocal_strictPartitionGrid_coe,continuousLocal_strictPartitionGrid_coe]
  exact Finset.le_sup' (fun j => δ.point (j+1)-δ.point j) (Finset.mem_range.mpr hi)

lemma continuousLocal_strictPartition_quadratic_identity {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) {T : ℝ≥0} (δ : IntervalPartition 0 (T : ℝ)) (ω : Ω) :
    brownianPartitionQuadraticVariation (fun r => M r.toNNReal) δ ω=
      (M T ω)^2-(M 0 ω)^2-
        2*continuousLocal_gridTransform M (continuousLocal_strictPartitionGrid δ)
          (fun i => M (continuousLocal_strictPartitionGrid δ i)) δ.numSteps ω := by
  have hh := continuousLocal_simpleLeftSum_quadratic_identity M _
    (continuousLocal_strictPartitionGrid_mono δ) δ.numSteps T ω
  rw [continuousLocal_strictPartitionGrid_zero,continuousLocal_strictPartitionGrid_last,
    min_self,min_eq_right (show (0 : ℝ≥0) ≤ T from bot_le)] at hh
  have hgrid := continuousLocal_gridLeftTransform_eq M _
    (continuousLocal_strictPartitionGrid_mono δ) δ.numSteps
  rw [continuousLocal_strictPartitionGrid_last] at hgrid
  rw [← hgrid] at hh
  have hsum : (∑ i ∈ Finset.range δ.numSteps,
      (M (min T (continuousLocal_strictPartitionGrid δ (i+1))) ω-
        M (min T (continuousLocal_strictPartitionGrid δ i)) ω)^2)=
      brownianPartitionQuadraticVariation (fun r => M r.toNNReal) δ ω := by
    unfold brownianPartitionQuadraticVariation
    apply Finset.sum_congr rfl
    intro i hi
    have hiN := Finset.mem_range.mp hi
    have hle (j : ℕ) (hj : j ≤ δ.numSteps) : continuousLocal_strictPartitionGrid δ j ≤ T :=
      (continuousLocal_strictPartitionGrid_mono δ hj).trans_eq (continuousLocal_strictPartitionGrid_last δ)
    simp only [continuousLocal_strictPartitionGrid] at hle ⊢
    rw [min_eq_right (hle (i+1) (by omega)),min_eq_right (hle i (by omega))]
    simp only [sq_abs]
  rw [hsum] at hh
  linarith

end
end ProSto.Martingales
