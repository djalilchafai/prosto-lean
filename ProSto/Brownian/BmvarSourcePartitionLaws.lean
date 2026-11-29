import ProSto.Brownian.QuadraticVariationInfiniteVariationAssembly
import Mathlib.Probability.BrownianMotion.Basic

/-! Derive the actual finite-partition Gaussian increment data from the
original Brownian process, including the constant extension after the last point. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

theorem IntervalPartition.point_monotone {u v : ℝ} (δ : IntervalPartition u v) :
    Monotone δ.point := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < δ.numSteps
  · exact (δ.strict_mono i hi).le
  · rw [δ.point_after_last i (by omega), δ.point_after_last (i+1) (by omega)]

theorem IntervalPartition.point_nonneg {u v : ℝ} (δ : IntervalPartition u v)
    (hu : 0 ≤ u) (i : ℕ) : 0 ≤ δ.point i := by
  rw [← δ.point_zero] at hu
  exact hu.trans (δ.point_monotone (Nat.zero_le i))

theorem bmvar_partition_increment_independent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {u v : ℝ} (δ : IntervalPartition u v) (m : ℕ) :
    iIndepFun (fun i : Fin m => fun ω => B (δ.point (i.val+1)).toNNReal ω -
      B (δ.point i.val).toNNReal ω) P := by
  exact hB.toIsPreBrownianReal.hasIndepIncrements
    m (fun i : Fin (m+1) => (δ.point i.val).toNNReal)
    (fun i j hij => Real.toNNReal_le_toNNReal (δ.point_monotone hij))

theorem bmvar_partition_increment_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {u v : ℝ} (δ : IntervalPartition u v) (hu : 0 ≤ u) (i : ℕ) :
    HasLaw (fun ω => B (δ.point (i+1)).toNNReal ω-B (δ.point i).toNNReal ω)
      (gaussianReal 0 (δ.point (i+1)-δ.point i).toNNReal) P := by
  have h := hB.toIsPreBrownianReal.hasLaw_sub (δ.point (i+1)).toNNReal (δ.point i).toNNReal
  have hi := δ.point_nonneg hu i
  have hj := δ.point_nonneg hu (i+1)
  have he : nndist ((δ.point (i+1)).toNNReal : ℝ) ((δ.point i).toNNReal : ℝ) =
      (δ.point (i+1)-δ.point i).toNNReal := by
    apply NNReal.eq
    simp only [coe_nndist, Real.dist_eq, Real.coe_toNNReal _ hi, Real.coe_toNNReal _ hj,
      abs_of_nonneg (sub_nonneg.mpr (δ.point_monotone (Nat.le_succ i))),
      Real.coe_toNNReal _ (sub_nonneg.mpr (δ.point_monotone (Nat.le_succ i)))]
  convert h using 1
  congr 1
  exact he.symm

end ProSto.Brownian
