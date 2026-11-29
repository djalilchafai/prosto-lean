import ProSto.Basics.StableLevyM1ClockLeftLimits

/-! Physical time enforces a strict gap between distinct clock fibers;
each listed knot has a positive vertical clock interval. -/
open Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1ClockBeforeAtom_le (u : ℕ → ℝ≥0) (j : ℕ) (t : ℝ≥0) :
    stableLevyM1ClockBeforeAtom u j t ≤ stableLevyM1ClockAtom u j t := by
  unfold stableLevyM1ClockBeforeAtom stableLevyM1ClockAtom stableLevyLocalJ1CutJump
  by_cases ht : u j < t
  · simp only [ite_eq_left ht,ite_eq_right (not_lt.mpr ht.le),le_refl]
  · by_cases hh : t < u j
    · simp only [ite_eq_right ht,ite_eq_left hh,le_refl]
    · simp only [ite_eq_right ht,ite_eq_right hh,mul_zero,mul_one]
      exact (stableLevyM1ClockWeight_pos j).le

theorem stableLevyM1ClockMinus_le_plus (u : ℕ → ℝ≥0) (t : ℝ≥0) :
    stableLevyM1ClockMinus u t ≤ stableLevyM1ClockPlus u t := by
  have hh := (stableLevyM1ClockBeforeAtom_summable u t).tsum_le_tsum
    (fun j => stableLevyM1ClockBeforeAtom_le u j t) (stableLevyM1ClockAtom_summable u t)
  unfold stableLevyM1ClockMinus stableLevyM1ClockPlus
  linarith

theorem stableLevyM1Clock_fiber_gap (u : ℕ → ℝ≥0) (s t : ℝ≥0) (hst : s < t) :
    (t : ℝ)-(s : ℝ) ≤ 2*(stableLevyM1ClockMinus u t-stableLevyM1ClockPlus u s) := by
  have hterm (j : ℕ) : stableLevyM1ClockAtom u j s ≤ stableLevyM1ClockBeforeAtom u j t := by
    unfold stableLevyM1ClockAtom stableLevyLocalJ1CutJump stableLevyM1ClockBeforeAtom
    by_cases hs : s < u j
    · by_cases ht : u j < t
      · simp only [ite_eq_left hs,ite_eq_left ht,mul_zero,mul_one]
        exact (stableLevyM1ClockWeight_pos j).le
      · simp only [ite_eq_left hs,ite_eq_right ht,le_refl]
    · have ht : u j < t := (not_lt.mp hs).trans_lt hst
      simp only [ite_eq_right hs,ite_eq_left ht,le_refl]
  have hh := (stableLevyM1ClockAtom_summable u s).tsum_le_tsum hterm
    (stableLevyM1ClockBeforeAtom_summable u t)
  unfold stableLevyM1ClockMinus stableLevyM1ClockPlus
  linarith

theorem stableLevyM1Clock_fiber_strict_gap (u : ℕ → ℝ≥0) (s t : ℝ≥0) (hst : s < t) :
    stableLevyM1ClockPlus u s < stableLevyM1ClockMinus u t := by
  have hh := stableLevyM1Clock_fiber_gap u s t hst
  have hreal : (s : ℝ) < (t : ℝ) := hst
  linarith

theorem stableLevyM1Clock_listed_atom_width (u : ℕ → ℝ≥0) (j : ℕ) :
    stableLevyM1ClockWeight j/2 ≤ stableLevyM1ClockPlus u (u j)-stableLevyM1ClockMinus u (u j) := by
  let a := fun k => stableLevyM1ClockAtom u k (u j)-stableLevyM1ClockBeforeAtom u k (u j)
  have hs : Summable a := (stableLevyM1ClockAtom_summable u (u j)).sub
    (stableLevyM1ClockBeforeAtom_summable u (u j))
  have ha (k : ℕ) : 0 ≤ a k := sub_nonneg.mpr (stableLevyM1ClockBeforeAtom_le u k (u j))
  have hj : a j = stableLevyM1ClockWeight j := by
    simp [a,stableLevyM1ClockAtom,stableLevyLocalJ1CutJump,stableLevyM1ClockBeforeAtom]
  have hh := hs.le_tsum j (fun k hk => ha k)
  rw [hj] at hh
  unfold stableLevyM1ClockPlus stableLevyM1ClockMinus
  have he : ∑' k,a k = (∑' k,stableLevyM1ClockAtom u k (u j))-
      ∑' k,stableLevyM1ClockBeforeAtom u k (u j) :=
    (stableLevyM1ClockAtom_summable u (u j)).tsum_sub (stableLevyM1ClockBeforeAtom_summable u (u j))
  rw [he] at hh
  linarith

end ProSto.Basics
