import ProSto.Basics.StableLevyM1GraphDistanceBounds

/-! Zero ordered M1 distance separates actual cadlag functions. Graph
set equality controls nonterminal values through genuine right continuity;
the oriented terminal-parametrization bound treats the last value. -/
open Set Filter Function
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1LeftValue_right_bound (y : StableLevyJ1Path)
    (t r : StableLevyJ1Time) (δ ε : ℝ) (htr : t < r) (hrδ : dist r t < δ)
    (hmod : ∀ u : StableLevyJ1Time,t < u → dist u t < δ → dist (y.val u) (y.val t) < ε) :
    dist (stableLevyM1LeftValue y r) (y.val t) ≤ ε := by
  apply (Metric.isClosed_closedBall : IsClosed (Metric.closedBall (y.val t) ε)).mem_of_mapClusterPt (mapClusterPt_leftLim y.val r)
  have hn : ∀ᶠ u in 𝓝 r,t < u ∧ dist u t < δ :=
    inter_mem (Ioi_mem_nhds htr) (Metric.isOpen_ball.mem_nhds hrδ)
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with u hu
  exact (hmod u hu.1 hu.2).le

theorem stableLevyM1Graph_value_bound (y : StableLevyJ1Path) (t : StableLevyJ1Time)
    (z c ε : ℝ) (hz : (t,z) ∈ stableLevyM1GraphSet y)
    (hl : dist (stableLevyM1LeftValue y t) c ≤ ε) (hr : dist (y.val t) c ≤ ε) : dist z c ≤ ε := by
  rw [Real.dist_eq,abs_le] at hl hr ⊢
  have hleft : c-ε ≤ min (stableLevyM1LeftValue y t) (y.val t) := le_min (by linarith [hl.1]) (by linarith [hr.1])
  have hright : max (stableLevyM1LeftValue y t) (y.val t) ≤ c+ε := max_le (by linarith [hl.2]) (by linarith [hr.2])
  constructor <;> linarith [hz.1,hz.2]

theorem stableLevyM1_graphs_eq_nonterminal (x y : StableLevyJ1Path)
    (he : stableLevyM1GraphSet x = stableLevyM1GraphSet y) (t : StableLevyJ1Time) (ht : t < 1) : x.val t = y.val t := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨δx,hδx,hx⟩ := Metric.continuousWithinAt_iff.mp (x.cadlag.isRightContinuous t) (ε/3) (by positivity)
  obtain ⟨δy,hδy,hy⟩ := Metric.continuousWithinAt_iff.mp (y.cadlag.isRightContinuous t) (ε/3) (by positivity)
  have hb : t.val < min 1 (t.val+min δx δy/4) := lt_min ht (by linarith [lt_min hδx hδy])
  obtain ⟨v,htv,hvb⟩ := exists_between hb
  let r : StableLevyJ1Time := ⟨v,⟨by linarith [t.property.1],(hvb.trans_le (min_le_left _ _)).le⟩⟩
  have htr : t < r := htv
  have hrdist : dist r t < min δx δy := by
    rw [Subtype.dist_eq,Real.dist_eq,abs_of_pos (show 0 < r.val-t.val from sub_pos.mpr htv)]
    have hv := hvb.trans_le (min_le_right _ _)
    change v-t.val < min δx δy
    linarith [lt_min hδx hδy]
  have hxr := hx htr (hrdist.trans_le (min_le_left _ _))
  have hyr := hy htr (hrdist.trans_le (min_le_right _ _))
  have hyl := stableLevyM1LeftValue_right_bound y t r δy (ε/3) htr
    (hrdist.trans_le (min_le_right _ _)) (fun u hu hud => hy hu hud)
  have hmem : (r,x.val r) ∈ stableLevyM1GraphSet y := by
    rw [← he]
    exact (stableLevyM1GraphCurrent x r).property
  have hvalue := stableLevyM1Graph_value_bound y r (x.val r) (y.val t) (ε/3) hmem hyl hyr.le
  have hh := dist_triangle (x.val t) (x.val r) (y.val t)
  rw [dist_comm (x.val t) (x.val r)] at hh
  linarith

theorem stableLevyM1EDist_eq_zero (x y : StableLevyJ1Path) (h : stableLevyM1EDist x y = 0) : x = y := by
  apply StableLevyJ1Path.ext
  funext t
  by_cases ht : t = 1
  · subst t
    apply edist_eq_zero.mp
    exact le_antisymm ((stableLevyM1EDist_terminal_bound x y).trans_eq h) bot_le
  · exact stableLevyM1_graphs_eq_nonterminal x y (stableLevyM1EDist_zero_graphs x y h) t
      (lt_of_le_of_ne (show t ≤ 1 from t.property.2) ht)

end ProSto.Basics
