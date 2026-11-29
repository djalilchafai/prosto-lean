import ProSto.Basics.StableLevyJ1KnotMap

/-! Explicit increasing homeomorphisms of the actual unit time interval.
Their maximum time displacement is at most the displacement of the moved
knot, including all endpoints. These are deterministic prerequisites for
finite-jump path mapping and càdlàg grid approximation. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1KnotMap_mem_Icc (r s : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hs0 : 0 < s) (hs1 : s < 1) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    stableLevyJ1KnotMap r s x ∈ Icc (0 : ℝ) 1 := by
  have hm := (stableLevyJ1KnotMap_strictMono r s hr0 hr1 hs0 hs1).monotone
  have hlo := hm hx.1
  have hhi := hm hx.2
  rw [stableLevyJ1KnotMap_zero r s hr0] at hlo
  rw [stableLevyJ1KnotMap_one r s hr1] at hhi
  exact ⟨hlo,hhi⟩

def stableLevyJ1KnotTimeChange (r s : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hs0 : 0 < s) (hs1 : s < 1) : StableLevyJ1TimeChange where
  toFun x := ⟨stableLevyJ1KnotMap r s x,stableLevyJ1KnotMap_mem_Icc r s hr0 hr1 hs0 hs1 x x.property⟩
  invFun x := ⟨stableLevyJ1KnotMap s r x,stableLevyJ1KnotMap_mem_Icc s r hs0 hs1 hr0 hr1 x x.property⟩
  left_inv x := Subtype.ext (stableLevyJ1KnotMap_inverse r s hr0 hr1 hs0 hs1 x)
  right_inv x := Subtype.ext (stableLevyJ1KnotMap_inverse s r hs0 hs1 hr0 hr1 x)
  map_rel_iff' := (stableLevyJ1KnotMap_strictMono r s hr0 hr1 hs0 hs1).le_iff_le

theorem stableLevyJ1KnotTimeChange_apply (r s : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hs0 : 0 < s) (hs1 : s < 1) :
    ((stableLevyJ1KnotTimeChange r s hr0 hr1 hs0 hs1 ⟨r,hr0.le,hr1.le⟩ : StableLevyJ1Time) : ℝ) = s := by
  change stableLevyJ1KnotMap r s r = s
  simp [stableLevyJ1KnotMap]

theorem stableLevyJ1KnotMap_displacement (r s : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |stableLevyJ1KnotMap r s x-x| ≤ |s-r| := by
  by_cases hxr : x ≤ r
  · have hc0 : 0 ≤ x/r := div_nonneg hx.1 hr0.le
    have hc1 : x/r ≤ 1 := (div_le_one hr0).mpr hxr
    have he : stableLevyJ1KnotMap r s x-x = (x/r)*(s-r) := by
      rw [stableLevyJ1KnotMap,ite_eq_left hxr]
      field_simp [hr0.ne']
      ring
    rw [he,abs_mul,abs_of_nonneg hc0]
    exact mul_le_of_le_one_left (abs_nonneg _) hc1
  · have hc0 : 0 ≤ (1-x)/(1-r) := div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hr1).le
    have hc1 : (1-x)/(1-r) ≤ 1 := (div_le_one (sub_pos.mpr hr1)).mpr (by linarith)
    have he : stableLevyJ1KnotMap r s x-x = ((1-x)/(1-r))*(s-r) := by
      rw [stableLevyJ1KnotMap,ite_eq_right hxr]
      field_simp [(sub_pos.mpr hr1).ne']
      ring
    rw [he,abs_mul,abs_of_nonneg hc0]
    exact mul_le_of_le_one_left (abs_nonneg _) hc1

theorem stableLevyJ1KnotTimeChange_time_error (r s : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hs0 : 0 < s) (hs1 : s < 1) :
    stableLevyJ1TimeError (stableLevyJ1KnotTimeChange r s hr0 hr1 hs0 hs1) ≤ ENNReal.ofReal |s-r| := by
  apply iSup_le
  intro t
  rw [edist_dist,Subtype.dist_eq,Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (stableLevyJ1KnotMap_displacement r s hr0 hr1 t t.property)

end ProSto.Basics
