import ProSto.Basics.StableLevyJ1SupportedKnotMap

/-! Supported clock homeomorphisms on the genuine unit interval, with
all past times fixed and an explicit uniform displacement bound. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1SupportedKnotMap_one (a r s : ℝ) (har : a < r) (hr1 : r < 1) :
    stableLevyJ1SupportedKnotMap a r s 1 = 1 := by
  rw [stableLevyJ1SupportedKnotMap,ite_eq_right (not_le.mpr (har.trans hr1)),ite_eq_right (not_le.mpr hr1)]
  field_simp [(sub_pos.mpr hr1).ne']
  ring

theorem stableLevyJ1SupportedKnotMap_knot (a r s : ℝ) (har : a < r) :
    stableLevyJ1SupportedKnotMap a r s r = s := by
  rw [stableLevyJ1SupportedKnotMap,ite_eq_right (not_le.mpr har),ite_eq_left le_rfl]
  rw [div_mul_cancel₀ _ (sub_pos.mpr har).ne']
  ring

theorem stableLevyJ1SupportedKnotMap_mem_Icc (a r s : ℝ)
    (ha : 0 ≤ a) (har : a < r) (has : a < s) (hr1 : r < 1) (hs1 : s < 1)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : stableLevyJ1SupportedKnotMap a r s x ∈ Icc (0 : ℝ) 1 := by
  have hm := (stableLevyJ1SupportedKnotMap_strictMono a r s har has hr1 hs1).monotone
  have hzero : stableLevyJ1SupportedKnotMap a r s 0 = 0 := by rw [stableLevyJ1SupportedKnotMap,ite_eq_left ha]
  have hlo := hm hx.1
  have hhi := hm hx.2
  rw [hzero] at hlo
  rw [stableLevyJ1SupportedKnotMap_one a r s har hr1] at hhi
  exact ⟨hlo,hhi⟩

def stableLevyJ1SupportedKnotTimeChange (a r s : ℝ)
    (ha : 0 ≤ a) (har : a < r) (has : a < s) (hr1 : r < 1) (hs1 : s < 1) : StableLevyJ1TimeChange where
  toFun x := ⟨stableLevyJ1SupportedKnotMap a r s x,stableLevyJ1SupportedKnotMap_mem_Icc a r s ha har has hr1 hs1 x x.property⟩
  invFun x := ⟨stableLevyJ1SupportedKnotMap a s r x,stableLevyJ1SupportedKnotMap_mem_Icc a s r ha has har hs1 hr1 x x.property⟩
  left_inv x := Subtype.ext (stableLevyJ1SupportedKnotMap_inverse a r s har has hr1 hs1 x)
  right_inv x := Subtype.ext (stableLevyJ1SupportedKnotMap_inverse a s r has har hs1 hr1 x)
  map_rel_iff' := (stableLevyJ1SupportedKnotMap_strictMono a r s har has hr1 hs1).le_iff_le

theorem stableLevyJ1SupportedKnotTimeChange_fix (a r s : ℝ)
    (ha : 0 ≤ a) (har : a < r) (has : a < s) (hr1 : r < 1) (hs1 : s < 1)
    (t : StableLevyJ1Time) (ht : (t : ℝ) ≤ a) :
    stableLevyJ1SupportedKnotTimeChange a r s ha har has hr1 hs1 t = t := by
  apply Subtype.ext
  change stableLevyJ1SupportedKnotMap a r s t = (t : ℝ)
  rw [stableLevyJ1SupportedKnotMap,ite_eq_left ht]

theorem stableLevyJ1SupportedKnotTimeChange_apply (a r s : ℝ)
    (ha : 0 ≤ a) (har : a < r) (has : a < s) (hr1 : r < 1) (hs1 : s < 1) :
    ((stableLevyJ1SupportedKnotTimeChange a r s ha har has hr1 hs1 ⟨r,ha.trans har.le,hr1.le⟩ : StableLevyJ1Time) : ℝ) = s :=
  stableLevyJ1SupportedKnotMap_knot a r s har

theorem stableLevyJ1SupportedKnotMap_displacement (a r s : ℝ)
    (har : a < r) (hr1 : r < 1) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    |stableLevyJ1SupportedKnotMap a r s x-x| ≤ |s-r| := by
  by_cases hxa : x ≤ a
  · rw [stableLevyJ1SupportedKnotMap,ite_eq_left hxa,sub_self,abs_zero]
    exact abs_nonneg _
  · rw [stableLevyJ1SupportedKnotMap,ite_eq_right hxa]
    by_cases hxr : x ≤ r
    · rw [ite_eq_left hxr]
      have hc0 : 0 ≤ (x-a)/(r-a) := div_nonneg (sub_pos.mpr (lt_of_not_ge hxa)).le (sub_pos.mpr har).le
      have hc1 : (x-a)/(r-a) ≤ 1 := (div_le_one (sub_pos.mpr har)).mpr (by linarith)
      have he : a+(s-a)/(r-a)*(x-a)-x = ((x-a)/(r-a))*(s-r) := by
        field_simp [(sub_pos.mpr har).ne']
        ring
      rw [he,abs_mul,abs_of_nonneg hc0]
      exact mul_le_of_le_one_left (abs_nonneg _) hc1
    · rw [ite_eq_right hxr]
      have hc0 : 0 ≤ (1-x)/(1-r) := div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hr1).le
      have hc1 : (1-x)/(1-r) ≤ 1 := (div_le_one (sub_pos.mpr hr1)).mpr (by linarith)
      have he : s+(1-s)/(1-r)*(x-r)-x = ((1-x)/(1-r))*(s-r) := by
        field_simp [(sub_pos.mpr hr1).ne']
        ring
      rw [he,abs_mul,abs_of_nonneg hc0]
      exact mul_le_of_le_one_left (abs_nonneg _) hc1

theorem stableLevyJ1SupportedKnotTimeChange_time_error (a r s : ℝ)
    (ha : 0 ≤ a) (har : a < r) (has : a < s) (hr1 : r < 1) (hs1 : s < 1) :
    stableLevyJ1TimeError (stableLevyJ1SupportedKnotTimeChange a r s ha har has hr1 hs1) ≤
      ENNReal.ofReal |s-r| := by
  apply iSup_le
  intro t
  rw [edist_dist,Subtype.dist_eq,Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (stableLevyJ1SupportedKnotMap_displacement a r s har hr1 t t.property)

end ProSto.Basics
