import ProSto.Basics.StableLevyM1Parametrization

/-! Every position of each clock fiber has its actual increasing
progress parameter; no positive-width assumption is made for unlisted
non-jump times. -/
open Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1ClockMinus_unit_bounds (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j)
    (hu1 : ∀ j,u j ≤ 1) (t : StableLevyJ1Time) :
    0 ≤ stableLevyM1ClockMinus u (stableLevyM1UnitNNReal t) ∧
      stableLevyM1ClockMinus u (stableLevyM1UnitNNReal t) ≤ 1 := by
  constructor
  · by_cases ht : t = 0
    · subst t
      change 0 ≤ stableLevyM1ClockMinus u 0
      rw [stableLevyM1ClockMinus_zero]
    · have hp : (0 : ℝ≥0) < stableLevyM1UnitNNReal t := lt_of_le_of_ne bot_le (by
        intro h;apply ht;apply Subtype.ext;exact congrArg NNReal.toReal h.symm)
      have hh := stableLevyM1Clock_fiber_strict_gap u 0 _ hp
      rw [stableLevyM1ClockPlus_zero u hu0] at hh
      exact hh.le
  · exact (stableLevyM1ClockMinus_le_plus u _).trans (stableLevyM1ClockPlus_unit_bounds u hu0 hu1 t).2

def stableLevyM1GraphClockFiberParameter (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j)
    (hu1 : ∀ j,u j ≤ 1) (t θ : StableLevyJ1Time) : StableLevyJ1Time :=
  ⟨(1-θ.val)*stableLevyM1ClockMinus u (stableLevyM1UnitNNReal t)+
    θ.val*stableLevyM1ClockPlus u (stableLevyM1UnitNNReal t),by
    have hb := stableLevyM1_segment_bounds
      (stableLevyM1ClockMinus u (stableLevyM1UnitNNReal t))
      (stableLevyM1ClockPlus u (stableLevyM1UnitNNReal t)) θ.val θ.property.1 θ.property.2
    rw [min_eq_left (stableLevyM1ClockMinus_le_plus u _),max_eq_right (stableLevyM1ClockMinus_le_plus u _)] at hb
    exact ⟨(stableLevyM1ClockMinus_unit_bounds u hu0 hu1 t).1.trans hb.1,
      hb.2.trans (stableLevyM1ClockPlus_unit_bounds u hu0 hu1 t).2⟩⟩

theorem stableLevyM1GraphClockFiberParameter_time (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j)
    (hu1 : ∀ j,u j ≤ 1) (t θ : StableLevyJ1Time) :
    stableLevyM1GraphClock u (stableLevyM1GraphClockFiberParameter u hu0 hu1 t θ) = t := by
  apply (stableLevyM1GraphClock_fiber u hu0 hu1 _ t).mpr
  have hb := stableLevyM1_segment_bounds
    (stableLevyM1ClockMinus u (stableLevyM1UnitNNReal t))
    (stableLevyM1ClockPlus u (stableLevyM1UnitNNReal t)) θ.val θ.property.1 θ.property.2
  simpa only [stableLevyM1GraphClockFiberParameter,min_eq_left (stableLevyM1ClockMinus_le_plus u _),
    max_eq_right (stableLevyM1ClockMinus_le_plus u _)] using hb

theorem stableLevyM1GraphClockFiberParameter_progress (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j)
    (hu1 : ∀ j,u j ≤ 1) (t θ : StableLevyJ1Time)
    (hwidth : stableLevyM1ClockMinus u (stableLevyM1UnitNNReal t) < stableLevyM1ClockPlus u (stableLevyM1UnitNNReal t)) :
    stableLevyM1GraphClockRamp u (stableLevyM1UnitNNReal t)
      (stableLevyM1GraphClockFiberParameter u hu0 hu1 t θ) = θ := by
  let a := stableLevyM1ClockMinus u (stableLevyM1UnitNNReal t)
  let b := stableLevyM1ClockPlus u (stableLevyM1UnitNNReal t)
  have he : ((1-θ.val)*a+θ.val*b-a)/(b-a) = θ.val := by
    apply (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hwidth))).mpr
    ring
  apply Subtype.ext
  change max 0 (min 1 (((1-θ.val)*a+θ.val*b-a)/(b-a))) = θ.val
  rw [he,min_eq_right θ.property.2,max_eq_right θ.property.1]

end ProSto.Basics
