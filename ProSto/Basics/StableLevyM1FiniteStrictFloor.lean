import ProSto.Basics.StableLevyM1FinitePolygonTimeBounds

/-! The actual predecessor cut and strict-left values of finite floor
paths. This derives the adjacent-grid interpolation interface from the
actual finite sorting/order model, including the terminal predecessor. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableLevyM1StrictCutFloor (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (t : StableLevyJ1Time) (ht : 0 < t) : StableLevyJ1Time :=
  (K.filter (fun c => c < t)).max' ⟨0,Finset.mem_filter.mpr ⟨h0,ht⟩⟩

theorem stableLevyM1StrictCutFloor_mem (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (t : StableLevyJ1Time) (ht : 0 < t) : stableLevyM1StrictCutFloor K h0 t ht ∈ K ∧ stableLevyM1StrictCutFloor K h0 t ht < t :=
  Finset.mem_filter.mp (Finset.max'_mem _ _)

theorem stableLevyM1StrictCutFloor_greatest (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (t : StableLevyJ1Time) (ht : 0 < t) (c : StableLevyJ1Time) (hc : c ∈ K) (hct : c < t) :
    c ≤ stableLevyM1StrictCutFloor K h0 t ht := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hc,hct⟩)

theorem stableLevyM1StrictCutFloor_near_left (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (t : StableLevyJ1Time) (ht : 0 < t) (s : StableLevyJ1Time)
    (hs : stableLevyM1StrictCutFloor K h0 t ht < s) (hst : s < t) :
    stableLevyFiniteCutFloor K h0 s = stableLevyM1StrictCutFloor K h0 t ht := by
  apply le_antisymm
  · exact stableLevyM1StrictCutFloor_greatest K h0 t ht _
      (stableLevyFiniteCutFloor_mem K h0 s).1 ((stableLevyFiniteCutFloor_mem K h0 s).2.trans_lt hst)
  · exact stableLevyFiniteCutFloor_greatest K h0 s _ (stableLevyM1StrictCutFloor_mem K h0 t ht).1 hs.le

def stableLevyM1FiniteCutPath (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (f : StableLevyJ1Time → ℝ) : StableLevyJ1Path :=
  stableLevyM1FinitePath (f 0) (stableLevyM1CutKnots K h0)
    (fun i => f (stableLevyFiniteCutTime K h0 i.succ)-f (stableLevyFiniteCutTime K h0 i.castSucc))

theorem stableLevyM1FiniteCutPath_apply (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (f : StableLevyJ1Time → ℝ) (t : StableLevyJ1Time) :
    (stableLevyM1FiniteCutPath K h0 f).val t = f (stableLevyFiniteCutFloor K h0 t) :=
  (stableLevyFiniteStep_jump_representation K h0 f t).symm

theorem stableLevyM1FiniteCutPath_left_value (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (f : StableLevyJ1Time → ℝ) (t : StableLevyJ1Time) (ht : 0 < t) :
    stableLevyM1LeftValue (stableLevyM1FiniteCutPath K h0 f) t = f (stableLevyM1StrictCutFloor K h0 t ht) := by
  haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  apply leftLim_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  have hn : ∀ᶠ s in 𝓝[<] t,stableLevyM1StrictCutFloor K h0 t ht < s :=
    (eventually_gt_nhds (stableLevyM1StrictCutFloor_mem K h0 t ht).2).filter_mono nhdsWithin_le_nhds
  filter_upwards [hn,self_mem_nhdsWithin] with s hs hst
  rw [stableLevyM1FiniteCutPath_apply,stableLevyM1StrictCutFloor_near_left K h0 t ht s hs hst]

theorem stableLevyM1FiniteCutFloor_at_cut (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (t : StableLevyJ1Time) (ht : t ∈ K) : stableLevyFiniteCutFloor K h0 t = t :=
  le_antisymm (stableLevyFiniteCutFloor_mem K h0 t).2 (stableLevyFiniteCutFloor_greatest K h0 t t ht le_rfl)

theorem stableLevyM1StrictCutFloor_off_cut (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (t : StableLevyJ1Time) (ht : 0 < t) (hnot : t ∉ K) :
    stableLevyM1StrictCutFloor K h0 t ht = stableLevyFiniteCutFloor K h0 t := by
  apply le_antisymm
  · exact stableLevyFiniteCutFloor_greatest K h0 t _ (stableLevyM1StrictCutFloor_mem K h0 t ht).1
      (stableLevyM1StrictCutFloor_mem K h0 t ht).2.le
  · apply stableLevyM1StrictCutFloor_greatest K h0 t ht _ (stableLevyFiniteCutFloor_mem K h0 t).1
    exact lt_of_le_of_ne (stableLevyFiniteCutFloor_mem K h0 t).2 (fun he => hnot (he ▸ (stableLevyFiniteCutFloor_mem K h0 t).1))

end ProSto.Basics
