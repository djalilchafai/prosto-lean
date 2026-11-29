import ProSto.Basics.StableLevyM1ParametrizationFiniteAlignment
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Separation.Hausdorff

/-! The actual ordered graph has a compact order topology and its actual
Euclidean coordinate map is continuous. This follows from the derived
onto parametrizations and density of its oriented graph order. -/
open Set Filter Function TopologicalSpace Topology
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1Graph_lt_iff (x : StableLevyJ1Path) (q r : StableLevyM1CompletedGraph x) :
    q < r ↔ q.val.1 < r.val.1 ∨ q.val.1 = r.val.1 ∧
      stableLevyM1GraphOrientation x q.val.1 q.val.2 < stableLevyM1GraphOrientation x r.val.1 r.val.2 := by
  change toLex (q.val.1,stableLevyM1GraphOrientation x q.val.1 q.val.2) <
    toLex (r.val.1,stableLevyM1GraphOrientation x r.val.1 r.val.2) ↔ _
  exact Prod.Lex.toLex_lt_toLex

instance stableLevyM1CompletedGraph_denselyOrdered (x : StableLevyJ1Path) : DenselyOrdered (StableLevyM1CompletedGraph x) := by
  constructor
  intro q r hqr
  rcases (stableLevyM1Graph_lt_iff x q r).mp hqr with ht | ⟨ht,hv⟩
  · let t : StableLevyJ1Time := ⟨(q.val.1.val+r.val.1.val)/2,by
      constructor <;> linarith [q.val.1.property.1,q.val.1.property.2,r.val.1.property.1,r.val.1.property.2]⟩
    refine ⟨stableLevyM1GraphCurrent x t,?_,?_⟩
    · apply (stableLevyM1Graph_lt_iff x _ _).mpr
      left
      change q.val.1.val < (q.val.1.val+r.val.1.val)/2
      have hh : q.val.1.val < r.val.1.val := ht
      linarith
    · apply (stableLevyM1Graph_lt_iff x _ _).mpr
      left
      change (q.val.1.val+r.val.1.val)/2 < r.val.1.val
      have hh : q.val.1.val < r.val.1.val := ht
      linarith
  · let m : StableLevyM1CompletedGraph x := ⟨(q.val.1,(q.val.2+r.val.2)/2),by
      have hq := q.property
      have hr := r.property
      change min (stableLevyM1LeftValue x r.val.1) (x.val r.val.1) ≤ r.val.2 ∧
        r.val.2 ≤ max (stableLevyM1LeftValue x r.val.1) (x.val r.val.1) at hr
      rw [← ht] at hr
      exact ⟨by linarith [hq.1,hr.1],by linarith [hq.2,hr.2]⟩⟩
    have hv' : stableLevyM1GraphOrientation x q.val.1 q.val.2 < stableLevyM1GraphOrientation x q.val.1 r.val.2 := by
      simpa only [← ht] using hv
    refine ⟨m,?_,?_⟩
    · apply (stableLevyM1Graph_lt_iff x _ _).mpr
      right
      refine ⟨rfl,?_⟩
      change stableLevyM1GraphOrientation x q.val.1 q.val.2 <
        stableLevyM1GraphOrientation x q.val.1 ((q.val.2+r.val.2)/2)
      unfold stableLevyM1GraphOrientation at hv' ⊢
      split_ifs at hv' ⊢ <;> linarith
    · apply (stableLevyM1Graph_lt_iff x _ _).mpr
      right
      refine ⟨ht,?_⟩
      change stableLevyM1GraphOrientation x q.val.1 ((q.val.2+r.val.2)/2) <
        stableLevyM1GraphOrientation x r.val.1 r.val.2
      rw [← ht]
      unfold stableLevyM1GraphOrientation at hv' ⊢
      split_ifs at hv' ⊢ <;> linarith

instance stableLevyM1CompletedGraph_topologicalSpace (x : StableLevyJ1Path) : TopologicalSpace (StableLevyM1CompletedGraph x) :=
  Preorder.topology _

instance stableLevyM1CompletedGraph_orderTopology (x : StableLevyJ1Path) : OrderTopology (StableLevyM1CompletedGraph x) := ⟨rfl⟩

theorem StableLevyM1Parametrization.continuous_graph {x : StableLevyJ1Path} (p : StableLevyM1Parametrization x) :
    Continuous p.curve := p.monotone.continuous_of_surjective p.surjective

instance stableLevyM1CompletedGraph_compactSpace (x : StableLevyJ1Path) : CompactSpace (StableLevyM1CompletedGraph x) := by
  obtain ⟨p⟩ := stableLevyM1Parametrization_nonempty x
  exact Function.Surjective.compactSpace p.continuous_graph p.surjective

theorem stableLevyM1Graph_val_continuous (x : StableLevyJ1Path) :
    Continuous (fun q : StableLevyM1CompletedGraph x => q.val) := by
  obtain ⟨p⟩ := stableLevyM1Parametrization_nonempty x
  have hQ : IsQuotientMap p.curve := p.continuous_graph.isClosedMap.isQuotientMap p.continuous_graph p.surjective
  exact hQ.continuous_iff.mpr p.continuous

end ProSto.Basics
