import ProSto.Basics.StableLevyM1FinitePolygonComparison

/-! The actual normalized grid on a finite physical horizon, including
its terminal observation time. Its floor and mesh are derived from the
ordinary integer floor, with the final partial cell retained. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableLevyM1RegularTick (q : ℝ) (hq : 0 < q) (j : Fin (⌊q⌋₊+1)) : StableLevyJ1Time :=
  ⟨(j.val : ℝ)/q,⟨div_nonneg (Nat.cast_nonneg _) hq.le,by
    apply (div_le_one hq).mpr
    exact (show (j.val : ℝ) ≤ (⌊q⌋₊ : ℝ) by exact_mod_cast Nat.le_of_lt_succ j.isLt).trans (Nat.floor_le hq.le)⟩⟩

def stableLevyM1RegularCutSet (q : ℝ) (hq : 0 < q) : Finset StableLevyJ1Time :=
  Finset.univ.image (stableLevyM1RegularTick q hq) ∪ {1}

theorem stableLevyM1RegularTick_mul (q : ℝ) (hq : 0 < q) (j : Fin (⌊q⌋₊+1)) :
    q*(stableLevyM1RegularTick q hq j).val = j.val := by
  change q*((j.val : ℝ)/q) = j.val
  rw [mul_div_cancel₀ _ hq.ne']

theorem stableLevyM1RegularTick_strictMono (q : ℝ) (hq : 0 < q) : StrictMono (stableLevyM1RegularTick q hq) := by
  intro i j hij
  change (i.val : ℝ)/q < (j.val : ℝ)/q
  exact (div_lt_div_iff_of_pos_right hq).mpr (by exact_mod_cast hij)

theorem stableLevyM1RegularCutSet_zero (q : ℝ) (hq : 0 < q) : 0 ∈ stableLevyM1RegularCutSet q hq := by
  apply Finset.mem_union_left
  apply Finset.mem_image.mpr
  refine ⟨0,Finset.mem_univ _,?_⟩
  apply Subtype.ext
  norm_num [stableLevyM1RegularTick]

theorem stableLevyM1RegularCutSet_one (q : ℝ) (hq : 0 < q) : 1 ∈ stableLevyM1RegularCutSet q hq :=
  Finset.mem_union_right _ (Finset.mem_singleton_self 1)

theorem stableLevyM1RegularCutSet_nonterminal (q : ℝ) (hq : 0 < q) (t : StableLevyJ1Time)
    (ht : t ∈ stableLevyM1RegularCutSet q hq) (ht1 : t < 1) :
    ∃ j : Fin (⌊q⌋₊+1),stableLevyM1RegularTick q hq j = t := by
  rcases Finset.mem_union.mp ht with ht | ht
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp ht
    exact ⟨j,he⟩
  · have he := Finset.mem_singleton.mp ht
    exact False.elim (ne_of_lt ht1 he)

def stableLevyM1RegularFloorIndex (q : ℝ) (hq : 0 < q) (t : StableLevyJ1Time) : Fin (⌊q⌋₊+1) :=
  ⟨⌊q*t.val⌋₊,Nat.lt_succ_of_le (Nat.floor_mono (mul_le_of_le_one_right hq.le t.property.2))⟩

theorem stableLevyM1RegularCutFloor (q : ℝ) (hq : 0 < q) (t : StableLevyJ1Time) (ht1 : t < 1) :
    stableLevyFiniteCutFloor (stableLevyM1RegularCutSet q hq) (stableLevyM1RegularCutSet_zero q hq) t =
      stableLevyM1RegularTick q hq (stableLevyM1RegularFloorIndex q hq t) := by
  let j := stableLevyM1RegularFloorIndex q hq t
  have hmem : stableLevyM1RegularTick q hq j ∈ stableLevyM1RegularCutSet q hq :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hle : stableLevyM1RegularTick q hq j ≤ t := by
    change (⌊q*t.val⌋₊ : ℝ)/q ≤ t.val
    exact (div_le_iff₀ hq).mpr (by simpa only [mul_comm] using Nat.floor_le (mul_nonneg hq.le t.property.1))
  apply le_antisymm
  · let c := stableLevyFiniteCutFloor (stableLevyM1RegularCutSet q hq) (stableLevyM1RegularCutSet_zero q hq) t
    have hc := stableLevyFiniteCutFloor_mem (stableLevyM1RegularCutSet q hq) (stableLevyM1RegularCutSet_zero q hq) t
    obtain ⟨k,hk⟩ := stableLevyM1RegularCutSet_nonterminal q hq c hc.1 (hc.2.trans_lt ht1)
    have hkt : (k.val : ℝ) ≤ q*t.val := by
      have hh : stableLevyM1RegularTick q hq k ≤ t := by rw [hk];exact hc.2
      change (k.val : ℝ)/q ≤ t.val at hh
      exact (div_le_iff₀ hq).mp hh |>.trans_eq (mul_comm _ _)
    have hkj : k.val ≤ j.val := (Nat.le_floor_iff (mul_nonneg hq.le t.property.1)).mpr hkt
    change c ≤ stableLevyM1RegularTick q hq j
    rw [← hk]
    exact (stableLevyM1RegularTick_strictMono q hq).monotone hkj
  · exact stableLevyFiniteCutFloor_greatest _ _ t _ hmem hle

theorem stableLevyM1RegularCutSet_mesh (q : ℝ) (hq : 0 < q) (t : StableLevyJ1Time) :
    dist (stableLevyFiniteCutFloor (stableLevyM1RegularCutSet q hq) (stableLevyM1RegularCutSet_zero q hq) t).val t.val ≤ 1/q := by
  by_cases ht : t = 1
  · subst t
    rw [stableLevyM1FiniteCutFloor_at_cut _ _ 1 (stableLevyM1RegularCutSet_one q hq),dist_self]
    positivity
  · have ht1 : t < 1 := lt_of_le_of_ne t.property.2 ht
    rw [stableLevyM1RegularCutFloor q hq t ht1,Real.dist_eq,abs_sub_comm]
    change |t.val-(⌊q*t.val⌋₊ : ℝ)/q| ≤ 1/q
    have hfloor : (⌊q*t.val⌋₊ : ℝ)/q ≤ t.val := (div_le_iff₀ hq).mpr (by
      simpa only [mul_comm] using Nat.floor_le (mul_nonneg hq.le t.property.1))
    rw [abs_of_nonneg (sub_nonneg.mpr hfloor)]
    calc
      _ = (q*t.val-(⌊q*t.val⌋₊ : ℝ))/q := by field_simp <;> ring
      _ ≤ 1/q := div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (q*t.val)]) hq.le

end ProSto.Basics
