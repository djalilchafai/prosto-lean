import ProSto.Brownian.DonskerPathSpace
import ProSto.Brownian.MBSLLNGridMartingale
import ProSto.Martingales.DoobMaximalSourceFinite

/-! A deterministic bound for the entire actual polygonal path by the
finite maximum of its actual discrete partial sums. -/
open MeasureTheory ProbabilityTheory Filter ProSto.Martingales
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Brownian

theorem donskerPolygonal_convex (x : ℕ → ℝ) (t : ℝ≥0) :
    donskerPolygonal x t =
      (1-((t : ℝ)-⌊(t : ℝ)⌋₊)) * (∑ k ∈ Finset.range ⌊(t : ℝ)⌋₊, x k) +
      ((t : ℝ)-⌊(t : ℝ)⌋₊) * (∑ k ∈ Finset.range (⌊(t : ℝ)⌋₊+1), x k) := by
  rw [Finset.sum_range_succ]
  unfold donskerPolygonal
  ring

theorem donskerPolygonal_abs_le_endpoints (x : ℕ → ℝ) (t : ℝ≥0) (C : ℝ)
    (h₀ : |∑ k ∈ Finset.range ⌊(t : ℝ)⌋₊, x k| ≤ C)
    (h₁ : |∑ k ∈ Finset.range (⌊(t : ℝ)⌋₊+1), x k| ≤ C) :
    |donskerPolygonal x t| ≤ C := by
  let a : ℝ := (t : ℝ)-⌊(t : ℝ)⌋₊
  have ha : 0 ≤ a := sub_nonneg.mpr (Nat.floor_le t.2)
  have ha1 : a ≤ 1 := by have := (Nat.lt_floor_add_one (t : ℝ)).le; dsimp [a]; linarith
  rw [donskerPolygonal_convex]
  calc
    _ ≤ |(1-a) * (∑ k ∈ Finset.range ⌊(t : ℝ)⌋₊, x k)| +
        |a * (∑ k ∈ Finset.range (⌊(t : ℝ)⌋₊+1), x k)| := abs_add_le _ _
    _ = (1-a) * |∑ k ∈ Finset.range ⌊(t : ℝ)⌋₊, x k| +
        a * |∑ k ∈ Finset.range (⌊(t : ℝ)⌋₊+1), x k| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha1), abs_of_nonneg ha]
    _ ≤ (1-a)*C + a*C := add_le_add
      (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ha1)) (mul_le_mul_of_nonneg_left h₁ ha)
    _ = C := by ring

theorem donsker_partial_sum_le_maximum {Ω : Type*} (X : ℕ → Ω → ℝ)
    (N m : ℕ) (ω : Ω) (hm : m ≤ N+1) :
    |∑ k ∈ Finset.range m, X k ω| ≤
      doobFiniteMaximum (fun j ω => |centeredIncrementPartialSum X j ω|) N ω := by
  have hnonneg : 0 ≤ doobFiniteMaximum (fun j ω => |centeredIncrementPartialSum X j ω|) N ω :=
    (abs_nonneg (centeredIncrementPartialSum X 0 ω)).trans
      (doobSource_coordinate_le_maximum (fun j ω => |centeredIncrementPartialSum X j ω|) ω 0 N (Nat.zero_le N))
  cases m with
  | zero => simpa using hnonneg
  | succ m =>
    have hh := doobSource_coordinate_le_maximum
      (fun j ω => |centeredIncrementPartialSum X j ω|) ω m N (by omega)
    simpa only [centeredIncrementPartialSum, Finset.sum_apply] using hh

theorem donskerWalk_compact_maximum_bound {Ω : Type*} (X : ℕ → Ω → ℝ)
    (v : ℝ) (n : ℕ) (R t : ℝ≥0) (ht : t ≤ R) (ω : Ω) :
    |donskerWalk X v n t ω| ≤
      doobFiniteMaximum (fun j ω => |centeredIncrementPartialSum X j ω|)
        ⌊(n : ℝ)*(R : ℝ)⌋₊ ω / Real.sqrt ((n : ℝ)*v) := by
  let N := ⌊(n : ℝ)*(R : ℝ)⌋₊
  have hfloor : ⌊((n : ℝ≥0)*t : ℝ≥0)⌋₊ ≤ N :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n))
  have hmax := donskerPolygonal_abs_le_endpoints (fun k => X k ω) ((n : ℝ≥0)*t) _
    (donsker_partial_sum_le_maximum X N _ ω (by exact Nat.le_succ_of_le hfloor))
    (donsker_partial_sum_le_maximum X N _ ω (Nat.succ_le_succ hfloor))
  unfold donskerWalk
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right hmax (Real.sqrt_nonneg _)

end ProSto.Brownian
