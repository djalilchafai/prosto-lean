import ProSto.Basics.StableLevyM1NormalizedStep

/-! Deterministic genuine M1 error between the literal normalized polygon
and actual floor-step walk. Only the mesh and final increment enter;
all earlier jumps may be arbitrarily large or have either sign. -/
open Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1NormalizedTerminalRemainder_bound (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q) :
    |stableLevyM1NormalizedTerminalRemainder w q| ≤ |w ⌊q⌋₊| := by
  have hf0 : 0 ≤ q-(⌊q⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le hq.le)
  have hf1 : q-(⌊q⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one q]
  unfold stableLevyM1NormalizedTerminalRemainder
  rw [abs_mul,abs_of_nonneg hf0]
  exact mul_le_of_le_one_left (abs_nonneg _) hf1

theorem stableLevyM1NormalizedStep_floor_bound (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q) :
    stableLevyM1EDist (stableLevyM1NormalizedStep w q hq) (stableLevyM1NormalizedFloorPolygon w q hq) ≤
      ENNReal.ofReal |w ⌊q⌋₊| := by
  apply stableLevyM1EDist_uniform_bound
  intro t
  change dist ((stableLevyM1NormalizedFloorPolygon w q hq).val t-
    stableLevyM1NormalizedTerminalRemainder w q*stableLevyJ1CutJump 1 t)
    ((stableLevyM1NormalizedFloorPolygon w q hq).val t) ≤ _
  by_cases ht : t < 1
  · simp only [stableLevyJ1CutJump,ite_eq_left ht,mul_zero,sub_zero,dist_self]
    exact abs_nonneg _
  · simp only [stableLevyJ1CutJump,ite_eq_right ht,mul_one,Real.dist_eq]
    have he : (stableLevyM1NormalizedFloorPolygon w q hq).val t-stableLevyM1NormalizedTerminalRemainder w q-
        (stableLevyM1NormalizedFloorPolygon w q hq).val t = -stableLevyM1NormalizedTerminalRemainder w q := by ring
    rw [he,abs_neg]
    exact stableLevyM1NormalizedTerminalRemainder_bound w q hq

theorem stableLevyM1NormalizedFloorPolygon_bound (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q) :
    stableLevyM1EDist (stableLevyM1NormalizedFloorPolygon w q hq) (stableLevyM1NormalizedPolygon w q hq) ≤
      ENNReal.ofReal (1/q) :=
  stableLevyM1_finite_polygon_step_bound _ (stableLevyM1RegularCutSet_zero q hq) (stableLevyM1RegularCutSet_one q hq)
    _ (stableLevyM1NormalizedPolygon_continuous w q hq) (stableLevyM1NormalizedPolygon_affine_cells w q hq)
    _ (stableLevyM1RegularCutSet_mesh q hq)

theorem stableLevyM1_normalized_polygon_step_bound (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q) :
    stableLevyM1EDist (stableLevyM1NormalizedStep w q hq) (stableLevyM1NormalizedPolygon w q hq) ≤
      ENNReal.ofReal (1/q+|w ⌊q⌋₊|) := by
  apply (stableLevyM1EDist_triangle _ (stableLevyM1NormalizedFloorPolygon w q hq) _).trans
  apply (add_le_add (stableLevyM1NormalizedStep_floor_bound w q hq) (stableLevyM1NormalizedFloorPolygon_bound w q hq)).trans_eq
  rw [add_comm,← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]

theorem stableLevyM1_normalized_polygon_step_dist_bound (w : ℕ → ℝ) (q : ℝ) (hq : 0 < q) :
    dist (stableLevyM1PathOfJ1 (stableLevyM1NormalizedStep w q hq)) (stableLevyM1PathOfJ1 (stableLevyM1NormalizedPolygon w q hq)) ≤
      1/q+|w ⌊q⌋₊| := by
  change (stableLevyM1EDist (stableLevyM1NormalizedStep w q hq) (stableLevyM1NormalizedPolygon w q hq)).toReal ≤ _
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (stableLevyM1_normalized_polygon_step_bound w q hq)
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ 1/q+|w ⌊q⌋₊| by positivity)] using hh

end ProSto.Basics
