import ProSto.Basics.StableLevyCadlagFiniteStepApproximation
import Mathlib.Order.Filter.Finite

/-! The actual finite-cut floor approximation is cadlag for every choice
of its finitely many values. Both endpoint conventions are explicit. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyFiniteCutFloor_right_eventually (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K) (t : StableLevyJ1Time) :
    ∀ᶠ x in 𝓝[Ioi t] t,stableLevyFiniteCutFloor K h0 x = stableLevyFiniteCutFloor K h0 t := by
  have hnear : ∀ᶠ x in 𝓝 t,∀ c ∈ K,t < c → x < c := by
    apply K.eventually_all.mpr
    intro c hc
    by_cases htc : t < c
    · exact (eventually_lt_nhds htc).mono (fun x hx _ => hx)
    · exact Eventually.of_forall (fun x hx => False.elim (htc hx))
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx htx
  apply le_antisymm
  · have hmem := stableLevyFiniteCutFloor_mem K h0 x
    apply stableLevyFiniteCutFloor_greatest K h0 t _ hmem.1
    by_contra hh
    exact (not_lt.mpr hmem.2) (hx _ hmem.1 (not_le.mp hh))
  · have hmem := stableLevyFiniteCutFloor_mem K h0 t
    exact stableLevyFiniteCutFloor_greatest K h0 x _ hmem.1 (hmem.2.trans htx.le)

theorem stableLevyFiniteCutFloor_left_eventually (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (t : StableLevyJ1Time) (ht : 0 < t) :
    ∃ q : StableLevyJ1Time,∀ᶠ x in 𝓝[Iio t] t,stableLevyFiniteCutFloor K h0 x = q := by
  let L := K.filter (fun c => c < t)
  have hL : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h0,ht⟩⟩
  let q := L.max' hL
  have hq : q ∈ K ∧ q < t := Finset.mem_filter.mp (Finset.max'_mem L hL)
  refine ⟨q,?_⟩
  have hnear : ∀ᶠ x in 𝓝[Iio t] t,q < x := (eventually_gt_nhds hq.2).filter_mono nhdsWithin_le_nhds
  filter_upwards [hnear,self_mem_nhdsWithin] with x hqx hxt
  apply le_antisymm
  · have hmem := stableLevyFiniteCutFloor_mem K h0 x
    exact Finset.le_max' L _ (Finset.mem_filter.mpr ⟨hmem.1,hmem.2.trans_lt hxt⟩)
  · exact stableLevyFiniteCutFloor_greatest K h0 x q hq.1 hqx.le

theorem stableLevyFiniteStep_isCadlag (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (f : StableLevyJ1Time → ℝ) : IsCadlag (fun t => f (stableLevyFiniteCutFloor K h0 t)) := by
  constructor
  · intro t
    exact tendsto_const_nhds.congr' ((stableLevyFiniteCutFloor_right_eventually K h0 t).mono (fun x hx => congrArg f hx.symm))
  · intro t
    by_cases ht : t = 0
    · subst t
      refine ⟨f 0,?_⟩
      simp only [show Iio (0 : StableLevyJ1Time) = ∅ from Iio_bot,nhdsWithin_empty]
      exact tendsto_bot
    · obtain ⟨q,hq⟩ := stableLevyFiniteCutFloor_left_eventually K h0 t (bot_lt_iff_ne_bot.mpr ht)
      exact ⟨f q,tendsto_const_nhds.congr' (hq.mono (fun x hx => congrArg f hx.symm))⟩

def stableLevyFiniteStepPath (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (f : StableLevyJ1Time → ℝ) : StableLevyJ1Path :=
  ⟨fun t => f (stableLevyFiniteCutFloor K h0 t),stableLevyFiniteStep_isCadlag K h0 f⟩

end ProSto.Basics
