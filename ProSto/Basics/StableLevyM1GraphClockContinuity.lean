import ProSto.Basics.StableLevyM1UnitGraphClock

/-! The derived common graph clock is a continuous nondecreasing
surjection, with the exact positive flat fibers at every listed knot. -/
open Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1GraphClock_mono (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1) :
    Monotone (stableLevyM1GraphClock u) := by
  intro s t hst
  by_contra h
  have hh := stableLevyM1Clock_fiber_strict_gap u
    (stableLevyM1UnitNNReal (stableLevyM1GraphClock u t))
    (stableLevyM1UnitNNReal (stableLevyM1GraphClock u s)) (not_le.mp h)
  have hs := stableLevyM1GraphClock_bounds u hu0 hu1 s
  have ht := stableLevyM1GraphClock_bounds u hu0 hu1 t
  have hstR : s.val ≤ t.val := hst
  linarith

theorem stableLevyM1GraphClock_lipschitz (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1) :
    LipschitzWith 2 (stableLevyM1GraphClock u) := by
  have hb (s t : StableLevyJ1Time) (hst : s ≤ t) :
      (stableLevyM1GraphClock u t).val-(stableLevyM1GraphClock u s).val ≤ 2*(t.val-s.val) := by
    have hq := stableLevyM1GraphClock_mono u hu0 hu1 hst
    rcases lt_or_eq_of_le hq with hq | hq
    · have hh := stableLevyM1Clock_fiber_gap u
        (stableLevyM1UnitNNReal (stableLevyM1GraphClock u s))
        (stableLevyM1UnitNNReal (stableLevyM1GraphClock u t)) hq
      have hs := stableLevyM1GraphClock_bounds u hu0 hu1 s
      have ht := stableLevyM1GraphClock_bounds u hu0 hu1 t
      change (stableLevyM1GraphClock u t).val-(stableLevyM1GraphClock u s).val ≤ _ at hh
      linarith [hs.2,ht.1]
    · rw [hq,sub_self]
      have hstR : s.val ≤ t.val := hst
      linarith
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rcases le_total s t with hst | hts
  · have hq := stableLevyM1GraphClock_mono u hu0 hu1 hst
    simp only [Subtype.dist_eq,Real.dist_eq,NNReal.coe_ofNat]
    rw [abs_sub_comm (stableLevyM1GraphClock u s).val,abs_of_nonneg (sub_nonneg.mpr (show (stableLevyM1GraphClock u s).val ≤ (stableLevyM1GraphClock u t).val from hq)),
      abs_sub_comm s.val,abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ t.val from hst))]
    exact hb s t hst
  · have hq := stableLevyM1GraphClock_mono u hu0 hu1 hts
    simp only [Subtype.dist_eq,Real.dist_eq,NNReal.coe_ofNat]
    rw [abs_of_nonneg (sub_nonneg.mpr (show (stableLevyM1GraphClock u t).val ≤ (stableLevyM1GraphClock u s).val from hq)),abs_of_nonneg (sub_nonneg.mpr (show t.val ≤ s.val from hts))]
    exact hb t s hts

theorem stableLevyM1GraphClock_continuous (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1) :
    Continuous (stableLevyM1GraphClock u) := (stableLevyM1GraphClock_lipschitz u hu0 hu1).continuous

theorem stableLevyM1GraphClock_fiber (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1)
    (s t : StableLevyJ1Time) : stableLevyM1GraphClock u s = t ↔
      stableLevyM1ClockMinus u (stableLevyM1UnitNNReal t) ≤ s.val ∧
        s.val ≤ stableLevyM1ClockPlus u (stableLevyM1UnitNNReal t) := by
  constructor
  · intro h
    simpa only [h] using stableLevyM1GraphClock_bounds u hu0 hu1 s
  · intro h
    have he := stableLevyM1Clock_fiber_unique u s.val _ _ (stableLevyM1GraphClock_bounds u hu0 hu1 s) h
    apply Subtype.ext
    exact congrArg NNReal.toReal he

theorem stableLevyM1GraphClock_surjective (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j) (hu1 : ∀ j,u j ≤ 1) :
    Surjective (stableLevyM1GraphClock u) := by
  intro t
  let s : StableLevyJ1Time := ⟨stableLevyM1ClockPlus u (stableLevyM1UnitNNReal t),
    stableLevyM1ClockPlus_unit_bounds u hu0 hu1 t⟩
  refine ⟨s,(stableLevyM1GraphClock_fiber u hu0 hu1 s t).mpr ?_⟩
  exact ⟨stableLevyM1ClockMinus_le_plus u _,le_rfl⟩

end ProSto.Basics
