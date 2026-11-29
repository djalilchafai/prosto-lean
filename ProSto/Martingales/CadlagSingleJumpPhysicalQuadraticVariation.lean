import ProSto.Brownian.QuadraticVariationInfiniteVariationAssembly
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Exact squared-increment identity on EVERY strict physical partition
for an actual one-jump path. This is a càdlàg identity, not an application
of the continuous-only quadratic-variation predicate. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 def sourceCadlagUnitStep (t : ℝ≥0) : ℝ := if 1≤t then 1 else 0
 def sourceCadlagOneJump {Ω : Type*} (X : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  sourceCadlagUnitStep t*X ω

 theorem sourceCadlagUnitStep_increment_square (s t : ℝ≥0) (hst : s≤t) (x : ℝ) :
    (sourceCadlagUnitStep t*x-sourceCadlagUnitStep s*x)^2=
      (sourceCadlagUnitStep t-sourceCadlagUnitStep s)*x^2 := by
  by_cases hs : (1 : ℝ≥0) ≤ s
  · have ht : (1 : ℝ≥0) ≤ t := hs.trans hst
    simp [sourceCadlagUnitStep,hs,ht]
  · by_cases ht : (1 : ℝ≥0) ≤ t <;> simp [sourceCadlagUnitStep,hs,ht]

 theorem sourceCadlagOneJump_partition_exact {Ω : Type*} (X : Ω → ℝ)
    (T : ℝ≥0) (δ : IntervalPartition 0 (T : ℝ)) (ω : Ω) :
    brownianPartitionQuadraticVariation (fun r => sourceCadlagOneJump X r.toNNReal) δ ω=
      sourceCadlagUnitStep T*(X ω)^2 := by
  unfold brownianPartitionQuadraticVariation sourceCadlagOneJump
  calc
    (∑ i ∈ Finset.range δ.numSteps,
        |sourceCadlagUnitStep (δ.point (i+1)).toNNReal*X ω-
          sourceCadlagUnitStep (δ.point i).toNNReal*X ω|^2) =
      ∑ i ∈ Finset.range δ.numSteps,
        (sourceCadlagUnitStep (δ.point (i+1)).toNNReal-
          sourceCadlagUnitStep (δ.point i).toNNReal)*(X ω)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [sq_abs]
      exact sourceCadlagUnitStep_increment_square _ _
        (Real.toNNReal_mono (δ.strict_mono i (Finset.mem_range.mp hi)).le) _
    _ = (∑ i ∈ Finset.range δ.numSteps,
        (sourceCadlagUnitStep (δ.point (i+1)).toNNReal-
          sourceCadlagUnitStep (δ.point i).toNNReal))*(X ω)^2 := by rw [Finset.sum_mul]
    _ = (sourceCadlagUnitStep (δ.point δ.numSteps).toNNReal-
        sourceCadlagUnitStep (δ.point 0).toNNReal)*(X ω)^2 :=
      congrArg (fun z : ℝ => z*(X ω)^2) (Finset.sum_range_sub
        (fun i => sourceCadlagUnitStep (δ.point i).toNNReal) δ.numSteps)
    _ = sourceCadlagUnitStep T*(X ω)^2 := by
      rw [δ.point_last,δ.point_zero]
      simp [sourceCadlagUnitStep]

 theorem sourceCadlagOneJump_all_fine_mesh_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (T : ℝ≥0) :
    TendstoInMeasure P
      (fun δ : IntervalPartition 0 (T : ℝ) =>
        brownianPartitionQuadraticVariation (fun r => sourceCadlagOneJump X r.toNNReal) δ)
      (comap intervalPartitionMesh (𝓝 0)) (fun ω => sourceCadlagUnitStep T*(X ω)^2) := by
  intro ε hε
  have he : (fun δ : IntervalPartition 0 (T : ℝ) =>
      P {ω | ε≤edist (brownianPartitionQuadraticVariation
        (fun r => sourceCadlagOneJump X r.toNNReal) δ ω) (sourceCadlagUnitStep T*(X ω)^2)}) =
      (fun _ => 0) := by
    funext δ
    simp only [sourceCadlagOneJump_partition_exact,edist_self]
    simp [not_le_of_gt hε]
  rw [he]
  exact tendsto_const_nhds

end
end ProSto.Martingales
