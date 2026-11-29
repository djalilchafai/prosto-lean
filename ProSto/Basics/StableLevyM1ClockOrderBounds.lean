import ProSto.Basics.StableLevyM1ClockWeights

/-! Strict clock growth, exact boundary values and positive atoms of the
common graph clock are derived from its summable actual knot weights. -/
open Set Filter Function
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1ClockAtom_mono (u : ℕ → ℝ≥0) (j : ℕ) : Monotone (stableLevyM1ClockAtom u j) := by
  intro s t hst
  unfold stableLevyM1ClockAtom stableLevyLocalJ1CutJump
  by_cases hs : s < u j
  · by_cases ht : t < u j
    · simp only [ite_eq_left hs,ite_eq_left ht,le_refl]
    · simp only [ite_eq_left hs,ite_eq_right ht,mul_zero,mul_one]
      exact (stableLevyM1ClockWeight_pos j).le
  · have ht : ¬t < u j := fun ht => hs (hst.trans_lt ht)
    simp only [ite_eq_right hs,ite_eq_right ht,le_refl]

theorem stableLevyM1ClockPlus_growth (u : ℕ → ℝ≥0) (s t : ℝ≥0) (hst : s ≤ t) :
    (t : ℝ)-(s : ℝ) ≤ 2*(stableLevyM1ClockPlus u t-stableLevyM1ClockPlus u s) := by
  have hh := (stableLevyM1ClockAtom_summable u s).tsum_le_tsum
    (fun j => stableLevyM1ClockAtom_mono u j hst) (stableLevyM1ClockAtom_summable u t)
  unfold stableLevyM1ClockPlus
  linarith

theorem stableLevyM1ClockPlus_strictMono (u : ℕ → ℝ≥0) : StrictMono (stableLevyM1ClockPlus u) := by
  intro s t hst
  have hh := stableLevyM1ClockPlus_growth u s t hst.le
  have hhst : (s : ℝ) < (t : ℝ) := hst
  linarith

theorem stableLevyM1ClockPlus_zero (u : ℕ → ℝ≥0) (hu : ∀ j,0 < u j) : stableLevyM1ClockPlus u 0 = 0 := by
  unfold stableLevyM1ClockPlus
  have hz : (fun j => stableLevyM1ClockAtom u j 0) = fun _ : ℕ => (0 : ℝ) := by
    funext j
    simp only [stableLevyM1ClockAtom,stableLevyLocalJ1CutJump,ite_eq_left (hu j),mul_zero]
  rw [hz,tsum_zero]
  norm_num

theorem stableLevyM1ClockPlus_one (u : ℕ → ℝ≥0) (hu : ∀ j,u j ≤ 1) : stableLevyM1ClockPlus u 1 = 1 := by
  unfold stableLevyM1ClockPlus
  have hz : (fun j => stableLevyM1ClockAtom u j 1) = stableLevyM1ClockWeight := by
    funext j
    simp only [stableLevyM1ClockAtom,stableLevyLocalJ1CutJump,ite_eq_right (not_lt.mpr (hu j)),mul_one]
  rw [hz,stableLevyM1ClockWeight_tsum]
  norm_num

theorem stableLevyM1ClockPlus_unit_bounds (u : ℕ → ℝ≥0) (hu0 : ∀ j,0 < u j)
    (hu1 : ∀ j,u j ≤ 1) (t : StableLevyJ1Time) :
    0 ≤ stableLevyM1ClockPlus u ⟨t.val,t.property.1⟩ ∧ stableLevyM1ClockPlus u ⟨t.val,t.property.1⟩ ≤ 1 := by
  have hm := (stableLevyM1ClockPlus_strictMono u).monotone
  constructor
  · simpa only [stableLevyM1ClockPlus_zero u hu0] using
      hm (show (0 : ℝ≥0) ≤ ⟨t.val,t.property.1⟩ from bot_le)
  · exact (hm (show (⟨t.val,t.property.1⟩ : ℝ≥0) ≤ 1 from t.property.2)).trans_eq
      (stableLevyM1ClockPlus_one u hu1)

end ProSto.Basics
