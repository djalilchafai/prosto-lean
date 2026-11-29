import ProSto.Basics.StableLevyJ1TimeChangeCost
import Mathlib.Tactic

/-! Actual piecewise linear time changes moving one interior time knot.
The inverse, strict order preservation and endpoint values are derived
from the explicit positive slopes, not supplied as a path contract. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyJ1KnotMap (r s x : ℝ) : ℝ :=
  if x ≤ r then s+(s/r)*(x-r) else s+((1-s)/(1-r))*(x-r)

theorem stableLevyJ1KnotMap_threshold (r s : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hs0 : 0 < s) (hs1 : s < 1) (x : ℝ) : stableLevyJ1KnotMap r s x ≤ s ↔ x ≤ r := by
  by_cases hx : x ≤ r
  · simp only [stableLevyJ1KnotMap,hx,ite_true,iff_true]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (div_pos hs0 hr0).le (sub_nonpos.mpr hx))
  · simp only [stableLevyJ1KnotMap,hx,ite_false,iff_false]
    have hp : 0 < ((1-s)/(1-r))*(x-r) := mul_pos (div_pos (sub_pos.mpr hs1) (sub_pos.mpr hr1)) (sub_pos.mpr (lt_of_not_ge hx))
    linarith

theorem stableLevyJ1KnotMap_strictMono (r s : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hs0 : 0 < s) (hs1 : s < 1) : StrictMono (stableLevyJ1KnotMap r s) := by
  intro x y hxy
  by_cases hx : x ≤ r
  · by_cases hy : y ≤ r
    · simp only [stableLevyJ1KnotMap,ite_eq_left hx,ite_eq_left hy]
      have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_right hxy r) (div_pos hs0 hr0)
      linarith
    · have hleft := (stableLevyJ1KnotMap_threshold r s hr0 hr1 hs0 hs1 x).mpr hx
      have hright : s < stableLevyJ1KnotMap r s y := lt_of_not_ge
        (fun hh => hy ((stableLevyJ1KnotMap_threshold r s hr0 hr1 hs0 hs1 y).mp hh))
      exact hleft.trans_lt hright
  · have hy : ¬y ≤ r := fun hh => hx (hxy.le.trans hh)
    simp only [stableLevyJ1KnotMap,ite_eq_right hx,ite_eq_right hy]
    have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_right hxy r)
      (div_pos (sub_pos.mpr hs1) (sub_pos.mpr hr1))
    linarith

theorem stableLevyJ1KnotMap_inverse (r s : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hs0 : 0 < s) (hs1 : s < 1) (x : ℝ) :
    stableLevyJ1KnotMap s r (stableLevyJ1KnotMap r s x) = x := by
  by_cases hx : x ≤ r
  · have hf := (stableLevyJ1KnotMap_threshold r s hr0 hr1 hs0 hs1 x).mpr hx
    rw [stableLevyJ1KnotMap,ite_eq_left hf,stableLevyJ1KnotMap,ite_eq_left hx]
    field_simp [hr0.ne',hs0.ne']
    ring
  · have hf : ¬stableLevyJ1KnotMap r s x ≤ s :=
      fun hh => hx ((stableLevyJ1KnotMap_threshold r s hr0 hr1 hs0 hs1 x).mp hh)
    rw [stableLevyJ1KnotMap,ite_eq_right hf,stableLevyJ1KnotMap,ite_eq_right hx]
    field_simp [(sub_pos.mpr hr1).ne',(sub_pos.mpr hs1).ne']
    ring

theorem stableLevyJ1KnotMap_zero (r s : ℝ) (hr0 : 0 < r) : stableLevyJ1KnotMap r s 0 = 0 := by
  simp only [stableLevyJ1KnotMap,ite_eq_left hr0.le]
  field_simp [hr0.ne']
  ring

theorem stableLevyJ1KnotMap_one (r s : ℝ) (hr1 : r < 1) : stableLevyJ1KnotMap r s 1 = 1 := by
  simp only [stableLevyJ1KnotMap,ite_eq_right (not_le.mpr hr1)]
  field_simp [(sub_pos.mpr hr1).ne']
  ring

def stableLevyJ1RealKnotIso (r s : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hs0 : 0 < s) (hs1 : s < 1) : ℝ ≃o ℝ where
  toFun := stableLevyJ1KnotMap r s
  invFun := stableLevyJ1KnotMap s r
  left_inv := stableLevyJ1KnotMap_inverse r s hr0 hr1 hs0 hs1
  right_inv := stableLevyJ1KnotMap_inverse s r hs0 hs1 hr0 hr1
  map_rel_iff' := (stableLevyJ1KnotMap_strictMono r s hr0 hr1 hs0 hs1).le_iff_le

end ProSto.Basics
