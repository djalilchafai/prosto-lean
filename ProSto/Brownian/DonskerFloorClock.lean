import Mathlib

/-! The actual integer observation clocks in the printed TLC argument.
Their scaled block lengths tend to the corresponding real time increments.
-/
open Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Brownian

def donskerFloorClock (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(n : ℝ)*(t : ℝ)⌋₊

theorem donskerFloorClock_mono (n : ℕ) : Monotone (donskerFloorClock n) := by
  intro s t hst
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))

theorem donsker_floor_ratio (t : ℝ≥0) :
    Tendsto (fun n : ℕ => (donskerFloorClock n t : ℝ) / n) atTop (𝓝 (t : ℝ)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ => (t : ℝ) - 1/(n : ℝ)) atTop (𝓝 (t : ℝ)) := by
    have hz : Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hn
    simpa only [sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (t : ℝ)) atTop (𝓝 (t : ℝ))).sub hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hh := (Nat.lt_floor_add_one ((n : ℝ)*(t : ℝ))).le
    apply (le_div_iff₀ hn').mpr
    dsimp only [donskerFloorClock]
    nlinarith [div_mul_cancel₀ (1 : ℝ) hn'.ne']
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    apply (div_le_iff₀ hn').mpr
    have hh := Nat.floor_le (mul_nonneg hn'.le t.2)
    change (⌊(n : ℝ)*(t : ℝ)⌋₊ : ℝ) ≤ (t : ℝ)*(n : ℝ)
    exact hh.trans_eq (mul_comm _ _)

theorem donsker_floor_block_ratio (s t : ℝ≥0) (hst : s ≤ t) :
    Tendsto (fun n : ℕ => ((donskerFloorClock n t - donskerFloorClock n s : ℕ) : ℝ) / n)
      atTop (𝓝 ((t : ℝ)-(s : ℝ))) := by
  have hh := (donsker_floor_ratio t).sub (donsker_floor_ratio s)
  convert hh using 1
  funext n
  rw [Nat.cast_sub (donskerFloorClock_mono n hst), sub_div]

theorem donsker_floor_block_tendsto (s t : ℝ≥0) (hst : s < t) :
    Tendsto (fun n : ℕ => donskerFloorClock n t - donskerFloorClock n s) atTop atTop := by
  have hp : 0 < (t : ℝ)-(s : ℝ) := sub_pos.mpr hst
  have hh := (donsker_floor_block_ratio s t hst.le).pos_mul_atTop hp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hr : Tendsto (fun n : ℕ => ((donskerFloorClock n t - donskerFloorClock n s : ℕ) : ℝ))
      atTop atTop := by
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [hr.eventually_ge_atTop (N : ℝ)] with n hn
  exact_mod_cast hn

end ProSto.Brownian
