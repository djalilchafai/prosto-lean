import ProSto.Basics.StableLevyJ1KnotMap

/-! Explicit piecewise-linear clock changes that fix all times up to a
cutoff a and move an interior knot r to s. These allow finite jump times
to be aligned without disturbing knots already aligned. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyJ1SupportedKnotMap (a r s x : ℝ) : ℝ :=
  if x ≤ a then x else if x ≤ r then a+((s-a)/(r-a))*(x-a)
  else s+((1-s)/(1-r))*(x-r)

theorem stableLevyJ1SupportedKnotMap_above_a (a r s : ℝ)
    (har : a < r) (has : a < s) (hr1 : r < 1) (hs1 : s < 1) (x : ℝ) (hax : a < x) :
    a < stableLevyJ1SupportedKnotMap a r s x := by
  rw [stableLevyJ1SupportedKnotMap,ite_eq_right (not_le.mpr hax)]
  by_cases hxr : x ≤ r
  · rw [ite_eq_left hxr]
    have hp := mul_pos (div_pos (sub_pos.mpr has) (sub_pos.mpr har)) (sub_pos.mpr hax)
    linarith
  · rw [ite_eq_right hxr]
    have hp := mul_pos (div_pos (sub_pos.mpr hs1) (sub_pos.mpr hr1)) (sub_pos.mpr (lt_of_not_ge hxr))
    linarith

theorem stableLevyJ1SupportedKnotMap_le_s (a r s : ℝ)
    (har : a < r) (has : a < s) (x : ℝ) (hxr : x ≤ r) :
    stableLevyJ1SupportedKnotMap a r s x ≤ s := by
  by_cases hxa : x ≤ a
  · rw [stableLevyJ1SupportedKnotMap,ite_eq_left hxa]
    exact hxa.trans has.le
  · rw [stableLevyJ1SupportedKnotMap,ite_eq_right hxa,ite_eq_left hxr]
    have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hxr a) (div_pos (sub_pos.mpr has) (sub_pos.mpr har)).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr har).ne'] at hm
    linarith

theorem stableLevyJ1SupportedKnotMap_gt_s (a r s : ℝ)
    (har : a < r) (hr1 : r < 1) (hs1 : s < 1) (x : ℝ) (hrx : r < x) :
    s < stableLevyJ1SupportedKnotMap a r s x := by
  rw [stableLevyJ1SupportedKnotMap,ite_eq_right (not_le.mpr (har.trans hrx)),ite_eq_right (not_le.mpr hrx)]
  have hp := mul_pos (div_pos (sub_pos.mpr hs1) (sub_pos.mpr hr1)) (sub_pos.mpr hrx)
  linarith

theorem stableLevyJ1SupportedKnotMap_strictMono (a r s : ℝ)
    (har : a < r) (has : a < s) (hr1 : r < 1) (hs1 : s < 1) :
    StrictMono (stableLevyJ1SupportedKnotMap a r s) := by
  intro x y hxy
  by_cases hxa : x ≤ a
  · rw [stableLevyJ1SupportedKnotMap,ite_eq_left hxa]
    by_cases hya : y ≤ a
    · rw [stableLevyJ1SupportedKnotMap,ite_eq_left hya]
      exact hxy
    · exact hxa.trans_lt (stableLevyJ1SupportedKnotMap_above_a a r s har has hr1 hs1 y (lt_of_not_ge hya))
  · have hya : ¬y ≤ a := fun h => hxa (hxy.le.trans h)
    by_cases hxr : x ≤ r
    · by_cases hyr : y ≤ r
      · rw [stableLevyJ1SupportedKnotMap,ite_eq_right hxa,ite_eq_left hxr,
          stableLevyJ1SupportedKnotMap,ite_eq_right hya,ite_eq_left hyr]
        have hp := mul_lt_mul_of_pos_left (sub_lt_sub_right hxy a) (div_pos (sub_pos.mpr has) (sub_pos.mpr har))
        linarith
      · exact (stableLevyJ1SupportedKnotMap_le_s a r s har has x hxr).trans_lt
          (stableLevyJ1SupportedKnotMap_gt_s a r s har hr1 hs1 y (lt_of_not_ge hyr))
    · have hyr : ¬y ≤ r := fun h => hxr (hxy.le.trans h)
      rw [stableLevyJ1SupportedKnotMap,ite_eq_right hxa,ite_eq_right hxr,
        stableLevyJ1SupportedKnotMap,ite_eq_right hya,ite_eq_right hyr]
      have hp := mul_lt_mul_of_pos_left (sub_lt_sub_right hxy r) (div_pos (sub_pos.mpr hs1) (sub_pos.mpr hr1))
      linarith

theorem stableLevyJ1SupportedKnotMap_inverse (a r s : ℝ)
    (har : a < r) (has : a < s) (hr1 : r < 1) (hs1 : s < 1) (x : ℝ) :
    stableLevyJ1SupportedKnotMap a s r (stableLevyJ1SupportedKnotMap a r s x) = x := by
  by_cases hxa : x ≤ a
  · have he : stableLevyJ1SupportedKnotMap a r s x = x := by
      rw [stableLevyJ1SupportedKnotMap,ite_eq_left hxa]
    rw [he,stableLevyJ1SupportedKnotMap,ite_eq_left hxa]
  · have hFa : ¬stableLevyJ1SupportedKnotMap a r s x ≤ a :=
      not_le.mpr (stableLevyJ1SupportedKnotMap_above_a a r s har has hr1 hs1 x (lt_of_not_ge hxa))
    by_cases hxr : x ≤ r
    · have hFs := stableLevyJ1SupportedKnotMap_le_s a r s har has x hxr
      rw [stableLevyJ1SupportedKnotMap,ite_eq_right hFa,ite_eq_left hFs,
        stableLevyJ1SupportedKnotMap,ite_eq_right hxa,ite_eq_left hxr]
      field_simp [(sub_pos.mpr har).ne',(sub_pos.mpr has).ne']
      ring
    · have hFs : ¬stableLevyJ1SupportedKnotMap a r s x ≤ s :=
        not_le.mpr (stableLevyJ1SupportedKnotMap_gt_s a r s har hr1 hs1 x (lt_of_not_ge hxr))
      rw [stableLevyJ1SupportedKnotMap,ite_eq_right hFa,ite_eq_right hFs,
        stableLevyJ1SupportedKnotMap,ite_eq_right hxa,ite_eq_right hxr]
      field_simp [(sub_pos.mpr hr1).ne',(sub_pos.mpr hs1).ne']
      ring

end ProSto.Basics
