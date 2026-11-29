import ProSto.Basics.StableLevyM1ExtendedDistance

/-! Ordered M1 distance controls the actual graph sets and actual terminal
values. Hausdorff distance is only a proved lower bound, never the M1
definition. Terminal values retain their oriented endpoint convention. -/
open Set Filter Function
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1Graph_current_terminal_max (x : StableLevyJ1Path) (q : StableLevyM1CompletedGraph x) :
    q ≤ stableLevyM1GraphCurrent x 1 := by
  rcases lt_or_eq_of_le q.val.1.property.2 with ht | ht
  · exact (stableLevyM1Graph_le_iff x _ _).mpr (Or.inl ht)
  · exact (stableLevyM1Graph_fiber_endpoints x 1 q (Subtype.ext ht)).2

theorem StableLevyM1Parametrization.terminal_value {x : StableLevyJ1Path} (p : StableLevyM1Parametrization x) :
    p.curve 1 = stableLevyM1GraphCurrent x 1 :=
  le_antisymm (stableLevyM1Graph_current_terminal_max x _) (p.le_terminal _)

theorem stableLevyM1EDist_terminal_bound (x y : StableLevyJ1Path) :
    edist (x.val 1) (y.val 1) ≤ stableLevyM1EDist x y := by
  apply le_iInf
  intro p
  apply le_iInf
  intro q
  have hh := stableLevyM1ParametricCost_eval_le p q 1
  rw [p.terminal_value,q.terminal_value,Prod.edist_eq] at hh
  exact (le_max_right _ _).trans hh

theorem stableLevyM1EDist_hausdorff_bound (x y : StableLevyJ1Path) :
    Metric.hausdorffEDist (stableLevyM1GraphSet x) (stableLevyM1GraphSet y) ≤ stableLevyM1EDist x y := by
  apply le_iInf
  intro p
  apply le_iInf
  intro q
  apply Metric.hausdorffEDist_le_of_mem_edist
  · intro a ha
    obtain ⟨t,ht⟩ := p.surjective ⟨a,ha⟩
    refine ⟨(q.curve t).val,(q.curve t).property,?_⟩
    have he : (p.curve t).val = a := congrArg StableLevyM1CompletedGraph.val ht
    rw [← he]
    exact stableLevyM1ParametricCost_eval_le p q t
  · intro b hb
    obtain ⟨t,ht⟩ := q.surjective ⟨b,hb⟩
    refine ⟨(p.curve t).val,(p.curve t).property,?_⟩
    have he : (q.curve t).val = b := congrArg StableLevyM1CompletedGraph.val ht
    rw [← he,edist_comm]
    exact stableLevyM1ParametricCost_eval_le p q t

theorem stableLevyM1EDist_zero_graphs (x y : StableLevyJ1Path) (h : stableLevyM1EDist x y = 0) :
    stableLevyM1GraphSet x = stableLevyM1GraphSet y := by
  apply ((stableLevyM1GraphSet_isClosed x).hausdorffEDist_zero_iff (stableLevyM1GraphSet_isClosed y)).mp
  apply le_antisymm _ bot_le
  exact (stableLevyM1EDist_hausdorff_bound x y).trans_eq h

end ProSto.Basics
