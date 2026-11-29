import ProSto.Basics.StableLevyJ1PathSpace
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Real

/-! The J1 extended distance of actual càdlàg paths on the compact
interval is finite, derived from their genuine local boundedness. -/
open Set Filter Bornology
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1Path_bounded (x : StableLevyJ1Path) : ∃ C > 0, ∀ t, ‖x.val t‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := (isBounded_image_of_isCadlag_of_isCompact x.cadlag
    (isCompact_univ : IsCompact (univ : Set StableLevyJ1Time))).exists_pos_norm_le
  exact ⟨C,hC,fun t => hbound _ ⟨t,mem_univ t,rfl⟩⟩

theorem stableLevyJ1Path_edist_lt_top (x y : StableLevyJ1Path) : edist x y < ⊤ := by
  obtain ⟨C,hC,hx⟩ := stableLevyJ1Path_bounded x
  obtain ⟨D,hD,hy⟩ := stableLevyJ1Path_bounded y
  apply lt_of_le_of_lt (stableLevyJ1EDist_le_cost x.val y.val (OrderIso.refl _))
  apply lt_of_le_of_lt (b := ENNReal.ofReal (C+D)) _ ENNReal.ofReal_lt_top
  apply max_le
  · simp only [stableLevyJ1TimeError,OrderIso.refl_apply,edist_self,iSup_const]
    exact bot_le
  · apply iSup_le
    intro t
    change edist (x.val t) (y.val t) ≤ ENNReal.ofReal (C+D)
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hx t) (hy t))

instance stableLevyJ1Path_metricSpace : MetricSpace StableLevyJ1Path :=
  EMetricSpace.toMetricSpace (fun x y => (stableLevyJ1Path_edist_lt_top x y).ne)

end ProSto.Basics
