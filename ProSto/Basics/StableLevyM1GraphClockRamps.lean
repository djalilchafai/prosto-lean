import ProSto.Basics.StableLevyM1GraphClockContinuity

/-! Continuous vertical-progress ramps in the derived common graph clock.
They switch from zero to one exactly across the clock fiber of a listed
knot; downward path jumps use the same increasing progress parameter. -/
open Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyM1GraphClockRamp (u : ℕ → ℝ≥0) (r : ℝ≥0) (s : StableLevyJ1Time) : StableLevyJ1Time :=
  stableLevyJ1ClippedTime ((s.val-stableLevyM1ClockMinus u r)/
    (stableLevyM1ClockPlus u r-stableLevyM1ClockMinus u r))

theorem stableLevyM1GraphClockRamp_continuous (u : ℕ → ℝ≥0) (r : ℝ≥0) :
    Continuous (stableLevyM1GraphClockRamp u r) :=
  stableLevyJ1ClippedTime_continuous.comp (by fun_prop)

theorem stableLevyM1GraphClockRamp_mono (u : ℕ → ℝ≥0) (r : ℝ≥0) :
    Monotone (stableLevyM1GraphClockRamp u r) := by
  intro s t hst
  change max 0 (min 1 ((s.val-stableLevyM1ClockMinus u r)/(stableLevyM1ClockPlus u r-stableLevyM1ClockMinus u r))) ≤
    max 0 (min 1 ((t.val-stableLevyM1ClockMinus u r)/(stableLevyM1ClockPlus u r-stableLevyM1ClockMinus u r)))
  apply max_le_max le_rfl
  apply min_le_min le_rfl
  exact div_le_div_of_nonneg_right (sub_le_sub_right (show s.val ≤ t.val from hst) _) (sub_nonneg.mpr (stableLevyM1ClockMinus_le_plus u r))

theorem stableLevyM1GraphClockRamp_before (u : ℕ → ℝ≥0) (r : ℝ≥0) (s : StableLevyJ1Time)
    (hs : s.val ≤ stableLevyM1ClockMinus u r) : stableLevyM1GraphClockRamp u r s = 0 := by
  apply Subtype.ext
  change max 0 (min 1 ((s.val-stableLevyM1ClockMinus u r)/(stableLevyM1ClockPlus u r-stableLevyM1ClockMinus u r))) = 0
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
    (sub_nonneg.mpr (stableLevyM1ClockMinus_le_plus u r)))

theorem stableLevyM1GraphClockRamp_after (u : ℕ → ℝ≥0) (r : ℝ≥0) (s : StableLevyJ1Time)
    (hr : stableLevyM1ClockMinus u r < stableLevyM1ClockPlus u r)
    (hs : stableLevyM1ClockPlus u r ≤ s.val) : stableLevyM1GraphClockRamp u r s = 1 := by
  apply Subtype.ext
  change max 0 (min 1 ((s.val-stableLevyM1ClockMinus u r)/(stableLevyM1ClockPlus u r-stableLevyM1ClockMinus u r))) = 1
  rw [min_eq_left ((one_le_div (sub_pos.mpr hr)).mpr (sub_le_sub_right hs _)),max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

theorem stableLevyM1GraphClockRamp_of_earlier_knot (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (r : ℝ≥0) (s : StableLevyJ1Time)
    (hr : stableLevyM1ClockMinus u r < stableLevyM1ClockPlus u r)
    (hlt : r < stableLevyM1UnitNNReal (stableLevyM1GraphClock u s)) :
    stableLevyM1GraphClockRamp u r s = 1 := by
  apply stableLevyM1GraphClockRamp_after u r s hr
  exact (stableLevyM1Clock_fiber_strict_gap u _ _ hlt).le.trans (stableLevyM1GraphClock_bounds u hu0 hu1 s).1

theorem stableLevyM1GraphClockRamp_of_later_knot (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (r : ℝ≥0) (s : StableLevyJ1Time) (hlt : stableLevyM1UnitNNReal (stableLevyM1GraphClock u s) < r) :
    stableLevyM1GraphClockRamp u r s = 0 := by
  apply stableLevyM1GraphClockRamp_before u r s
  exact (stableLevyM1GraphClock_bounds u hu0 hu1 s).2.trans (stableLevyM1Clock_fiber_strict_gap u _ _ hlt).le

end ProSto.Basics
