import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Floor approximation by dyadic rationals

This is the elementary density step for the dyadic block grids used in
`MBSLLN` (source `ch-brownien.tex:868–879`). It records the floor construction
`⌊u 2^m⌋ / 2^m` and its convergence to a nonnegative real `u`.
-/

open Filter Topology

namespace ProSto.Brownian

noncomputable def dyadicFloorApproximation (u : ℝ) (m : ℕ) : ℝ :=
  (⌊u * (2 : ℝ) ^ m⌋₊ : ℝ) / (2 : ℝ) ^ m

theorem tendsto_dyadicFloorApproximation (u : ℝ) (hu : 0 ≤ u) :
    Tendsto (dyadicFloorApproximation u) atTop (𝓝 u) := by
  have hPow : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hInv : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hPow
  have hLower : Tendsto (fun m : ℕ => u - ((2 : ℝ) ^ m)⁻¹)
      atTop (𝓝 u) := by simpa using tendsto_const_nhds.sub hInv
  have hUpper : Tendsto (fun _ : ℕ => u) atTop (𝓝 u) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hLower hUpper
  · intro m
    dsimp [dyadicFloorApproximation]
    have hd : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) _
    have hf := Nat.lt_floor_add_one (u * (2 : ℝ) ^ m)
    have hdiv : u < ((⌊u * (2 : ℝ) ^ m⌋₊ : ℝ) + 1) / (2 : ℝ) ^ m :=
      (lt_div_iff₀ hd).2 (by simpa using hf)
    have hrewrite : ((⌊u * (2 : ℝ) ^ m⌋₊ : ℝ) + 1) / (2 : ℝ) ^ m =
        (⌊u * (2 : ℝ) ^ m⌋₊ : ℝ) / (2 : ℝ) ^ m + ((2 : ℝ) ^ m)⁻¹ := by
      field_simp
    rw [hrewrite] at hdiv
    linarith
  · intro m
    dsimp [dyadicFloorApproximation]
    have hd : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) _
    have hf := Nat.floor_le (show 0 ≤ u * (2 : ℝ) ^ m by positivity)
    exact (div_le_iff₀ hd).2 hf

theorem dyadicFloorApproximation_mem_closure_range (u : ℝ) (hu : 0 ≤ u) :
    u ∈ closure (Set.range (dyadicFloorApproximation u)) := by
  apply Metric.mem_closure_range_iff_nat.mpr
  intro n
  have hε : 0 < (1 : ℝ) / (n + 1) := by positivity
  have hlim := tendsto_dyadicFloorApproximation u hu
  have hev : ∀ᶠ m : ℕ in atTop,
      dyadicFloorApproximation u m ∈ Metric.ball u (1 / (n + 1)) :=
    hlim (Metric.ball_mem_nhds u hε)
  obtain ⟨m, hm⟩ := hev.exists
  refine ⟨m, ?_⟩
  simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hm

end ProSto.Brownian
