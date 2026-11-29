import ProSto.Basics.StableLevyM1RegularFiniteGrid
import ProSto.Brownian.DonskerPolygonal

/-! Actual predecessor cells of the finite normalized grid, including
an observation in the last partial interpolation cell. -/
open Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1Regular_predecessor_cell (q : ℝ) (hq : 0 < q)
    (t : StableLevyJ1Time) (ht : 0 < t) :
    ∃ j : Fin (⌊q⌋₊+1),stableLevyM1RegularTick q hq j =
      stableLevyM1StrictCutFloor (stableLevyM1RegularCutSet q hq) (stableLevyM1RegularCutSet_zero q hq) t ht ∧
      q*t.val ≤ (j.val : ℝ)+1 := by
  let K := stableLevyM1RegularCutSet q hq
  let h0 := stableLevyM1RegularCutSet_zero q hq
  let a := stableLevyM1StrictCutFloor K h0 t ht
  have ha := stableLevyM1StrictCutFloor_mem K h0 t ht
  obtain ⟨j,hj⟩ := stableLevyM1RegularCutSet_nonterminal q hq a ha.1 (ha.2.trans_le t.property.2)
  refine ⟨j,hj,?_⟩
  by_cases hjN : j.val < ⌊q⌋₊
  · let k : Fin (⌊q⌋₊+1) := ⟨j.val+1,by omega⟩
    have hk : stableLevyM1RegularTick q hq k ∈ K :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
    have hnext : t ≤ stableLevyM1RegularTick q hq k := by
      by_contra h
      have hh := stableLevyM1StrictCutFloor_greatest K h0 t ht _ hk (not_le.mp h)
      have hlt : a < stableLevyM1RegularTick q hq k := by
        rw [← hj]
        exact stableLevyM1RegularTick_strictMono q hq (show j < k from Nat.lt_succ_self j.val)
      exact not_le_of_gt hlt hh
    have hh : q*t.val ≤ q*(stableLevyM1RegularTick q hq k).val := mul_le_mul_of_nonneg_left hnext hq.le
    rw [stableLevyM1RegularTick_mul] at hh
    simpa only [k,Nat.cast_add,Nat.cast_one] using hh
  · have he : j.val = ⌊q⌋₊ := by omega
    have hh : q*t.val ≤ q := mul_le_of_le_one_right hq.le t.property.2
    rw [he]
    exact hh.trans (Nat.lt_floor_add_one q).le

end ProSto.Basics
