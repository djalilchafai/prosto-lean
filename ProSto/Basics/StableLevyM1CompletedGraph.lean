import ProSto.Basics.StableLevyJ1FiniteDistance
import Mathlib.Data.Prod.Lex

/-! Actual ordered completed graphs for real cadlag paths on [0,1].
The initial left value is the actual initial value; a terminal jump is
retained. Vertical graph segments are oriented from the left limit to
the current value, including downward jumps. No M1 convergence, graph
parametrization, or graph compactness is supplied as a premise here. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableLevyM1LeftValue (x : StableLevyJ1Path) (t : StableLevyJ1Time) : ℝ := x.val.leftLim t

def stableLevyM1GraphSet (x : StableLevyJ1Path) : Set (StableLevyJ1Time × ℝ) :=
  {q | min (stableLevyM1LeftValue x q.1) (x.val q.1) ≤ q.2 ∧
    q.2 ≤ max (stableLevyM1LeftValue x q.1) (x.val q.1)}

structure StableLevyM1CompletedGraph (x : StableLevyJ1Path) where
  val : StableLevyJ1Time × ℝ
  property : val ∈ stableLevyM1GraphSet x

@[ext] theorem StableLevyM1CompletedGraph.ext {x : StableLevyJ1Path} {q r : StableLevyM1CompletedGraph x}
    (h : q.val = r.val) : q = r := by cases q;cases r;cases h;rfl

def stableLevyM1GraphCurrent (x : StableLevyJ1Path) (t : StableLevyJ1Time) : StableLevyM1CompletedGraph x :=
  ⟨(t,x.val t),min_le_right _ _,le_max_right _ _⟩

def stableLevyM1GraphLeft (x : StableLevyJ1Path) (t : StableLevyJ1Time) : StableLevyM1CompletedGraph x :=
  ⟨(t,stableLevyM1LeftValue x t),min_le_left _ _,le_max_left _ _⟩

def stableLevyM1GraphOrientation (x : StableLevyJ1Path) (t : StableLevyJ1Time) (v : ℝ) : ℝ :=
  if stableLevyM1LeftValue x t ≤ x.val t then v else -v

def stableLevyM1GraphOrderCode (x : StableLevyJ1Path) (q : StableLevyM1CompletedGraph x) :
    Lex (StableLevyJ1Time × ℝ) := toLex (q.val.1,stableLevyM1GraphOrientation x q.val.1 q.val.2)

theorem stableLevyM1GraphOrderCode_injective (x : StableLevyJ1Path) :
    Function.Injective (stableLevyM1GraphOrderCode x) := by
  intro q r he
  have hh : (q.val.1,stableLevyM1GraphOrientation x q.val.1 q.val.2) =
      (r.val.1,stableLevyM1GraphOrientation x r.val.1 r.val.2) := congrArg ofLex he
  have ht := congrArg Prod.fst hh
  change q.val.1 = r.val.1 at ht
  have hv := congrArg Prod.snd hh
  apply StableLevyM1CompletedGraph.ext
  apply Prod.ext ht
  change stableLevyM1GraphOrientation x q.val.1 q.val.2 = stableLevyM1GraphOrientation x r.val.1 r.val.2 at hv
  rw [← ht] at hv
  unfold stableLevyM1GraphOrientation at hv
  split_ifs at hv with h
  · exact hv
  · exact neg_injective hv

instance stableLevyM1CompletedGraph_linearOrder (x : StableLevyJ1Path) : LinearOrder (StableLevyM1CompletedGraph x) :=
  LinearOrder.lift' (stableLevyM1GraphOrderCode x) (stableLevyM1GraphOrderCode_injective x)

theorem stableLevyM1Graph_le_iff (x : StableLevyJ1Path) (q r : StableLevyM1CompletedGraph x) :
    q ≤ r ↔ q.val.1 < r.val.1 ∨ q.val.1 = r.val.1 ∧
      stableLevyM1GraphOrientation x q.val.1 q.val.2 ≤ stableLevyM1GraphOrientation x r.val.1 r.val.2 :=
  by
    change toLex (q.val.1,stableLevyM1GraphOrientation x q.val.1 q.val.2) ≤
      toLex (r.val.1,stableLevyM1GraphOrientation x r.val.1 r.val.2) ↔ _
    exact Prod.Lex.toLex_le_toLex

theorem stableLevyM1Graph_time_mono (x : StableLevyJ1Path) :
    Monotone (fun q : StableLevyM1CompletedGraph x => q.val.1) := by
  intro q r h
  rcases (stableLevyM1Graph_le_iff x q r).mp h with ht | ⟨ht,hv⟩
  · exact ht.le
  · exact ht.le

theorem stableLevyM1LeftValue_zero (x : StableLevyJ1Path) : stableLevyM1LeftValue x 0 = x.val 0 :=
  leftLim_eq_of_isBot (show IsBot (0 : StableLevyJ1Time) from fun _ => bot_le)

theorem stableLevyM1Graph_initial_fiber (x : StableLevyJ1Path) (q : StableLevyM1CompletedGraph x)
    (hq : q.val.1 = 0) : q = stableLevyM1GraphCurrent x 0 := by
  apply StableLevyM1CompletedGraph.ext
  apply Prod.ext hq
  have hb := q.property
  change min (stableLevyM1LeftValue x q.val.1) (x.val q.val.1) ≤ q.val.2 ∧
    q.val.2 ≤ max (stableLevyM1LeftValue x q.val.1) (x.val q.val.1) at hb
  rw [hq,stableLevyM1LeftValue_zero,min_self,max_self] at hb
  exact le_antisymm hb.2 hb.1

theorem stableLevyM1Graph_fiber_endpoints (x : StableLevyJ1Path) (t : StableLevyJ1Time)
    (q : StableLevyM1CompletedGraph x) (hq : q.val.1 = t) :
    stableLevyM1GraphLeft x t ≤ q ∧ q ≤ stableLevyM1GraphCurrent x t := by
  have hb := q.property
  change min (stableLevyM1LeftValue x q.val.1) (x.val q.val.1) ≤ q.val.2 ∧
    q.val.2 ≤ max (stableLevyM1LeftValue x q.val.1) (x.val q.val.1) at hb
  rw [hq] at hb
  constructor
  · apply (stableLevyM1Graph_le_iff x _ _).mpr
    right
    refine ⟨hq.symm,?_⟩
    change stableLevyM1GraphOrientation x t (stableLevyM1LeftValue x t) ≤ stableLevyM1GraphOrientation x q.val.1 q.val.2
    rw [hq]
    unfold stableLevyM1GraphOrientation
    split_ifs with h
    · simpa only [min_eq_left h] using hb.1
    · have hh := hb.2
      rw [max_eq_left (le_of_not_ge h)] at hh
      exact neg_le_neg hh
  · apply (stableLevyM1Graph_le_iff x _ _).mpr
    right
    refine ⟨hq,?_⟩
    change stableLevyM1GraphOrientation x q.val.1 q.val.2 ≤ stableLevyM1GraphOrientation x t (x.val t)
    rw [hq]
    unfold stableLevyM1GraphOrientation
    split_ifs with h
    · simpa only [max_eq_right h] using hb.2
    · have hh := hb.1
      rw [min_eq_right (le_of_not_ge h)] at hh
      exact neg_le_neg hh

end ProSto.Basics
