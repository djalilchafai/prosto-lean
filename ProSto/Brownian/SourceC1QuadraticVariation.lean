import ProSto.Brownian.BmvarSourceQuadraticLimit
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! The deterministic C¹ comparison in `ch-brownien.tex`, lines 506–509. -/

open Set Filter
open scoped Topology

namespace ProSto.Brownian

/-- On a compact interval the quadratic variation of a C¹ path is bounded by
the square of the supremum of its derivative times the mesh and the interval
length. Consequently it tends to zero over all subdivisions as the mesh shrinks. -/
theorem contDiffOn_quadratic_variation_mesh_bound_and_limit
    {u v : ℝ} (huv : u < v) (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Icc u v)) :
    let M := sSup ((fun x => |derivWithin f (Icc u v) x|) '' Icc u v)
    let r₂ := fun δ : IntervalPartition u v =>
      ∑ i ∈ Finset.range δ.numSteps, |f (δ.point (i + 1)) - f (δ.point i)| ^ 2
    (∀ δ, r₂ δ ≤ M ^ 2 * intervalPartitionMesh δ * (v - u)) ∧
      Tendsto r₂ (Filter.comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
  dsimp only
  let M := sSup ((fun x => |derivWithin f (Icc u v) x|) '' Icc u v)
  have hcont := (hf.continuousOn_derivWithin (uniqueDiffOn_Icc huv) le_rfl).abs
  have hderiv (x : ℝ) (hx : x ∈ Icc u v) : |derivWithin f (Icc u v) x| ≤ M :=
    le_csSup (isCompact_Icc.bddAbove_image hcont) ⟨x, hx, rfl⟩
  have hbound (δ : IntervalPartition u v) :
      (∑ i ∈ Finset.range δ.numSteps, |f (δ.point (i + 1)) - f (δ.point i)| ^ 2) ≤
        M ^ 2 * intervalPartitionMesh δ * (v - u) := by
    rw [← δ.step_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    let dt := δ.point (i + 1) - δ.point i
    have hdt : 0 ≤ dt := sub_nonneg.mpr (δ.strict_mono i hi').le
    have hinc := (convex_Icc u v).norm_image_sub_le_of_norm_derivWithin_le
      (hf.differentiableOn one_ne_zero) hderiv
      (δ.point_in_interval i hi'.le) (δ.point_in_interval (i + 1) hi')
    change |f (δ.point (i + 1)) - f (δ.point i)| ≤ M * |dt| at hinc
    rw [abs_of_nonneg hdt] at hinc
    change |f (δ.point (i + 1)) - f (δ.point i)| ^ 2 ≤ M ^ 2 * intervalPartitionMesh δ * dt
    calc
      _ ≤ (M * dt) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hinc 2
      _ = M ^ 2 * dt * dt := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (δ.step_le_mesh i hi') (sq_nonneg M)) hdt
  refine ⟨hbound, squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hbound ?_⟩
  have hmesh : Tendsto (intervalPartitionMesh (u := u) (v := v))
      (Filter.comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := tendsto_comap
  simpa only [mul_zero, zero_mul] using (hmesh.const_mul (M ^ 2)).mul_const (v - u)

end ProSto.Brownian
