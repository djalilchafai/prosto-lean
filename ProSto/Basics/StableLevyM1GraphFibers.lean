import ProSto.Basics.StableLevyM1CompletedGraph

/-! Actual vertical completed-graph fibers, their oriented continuous
parameter and exact coverage. Degenerate and downward fibers are retained. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1_segment_bounds (a b θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    min a b ≤ (1-θ)*a+θ*b ∧ (1-θ)*a+θ*b ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,max_eq_right h]
    constructor <;> nlinarith
  · rw [min_eq_right h,max_eq_left h]
    constructor <;> nlinarith

def stableLevyM1GraphFiberPoint (x : StableLevyJ1Path) (t θ : StableLevyJ1Time) : StableLevyM1CompletedGraph x :=
  ⟨(t,(1-θ.val)*stableLevyM1LeftValue x t+θ.val*x.val t),
    stableLevyM1_segment_bounds _ _ _ θ.property.1 θ.property.2⟩

theorem stableLevyM1GraphFiberPoint_zero (x : StableLevyJ1Path) (t : StableLevyJ1Time) :
    stableLevyM1GraphFiberPoint x t 0 = stableLevyM1GraphLeft x t := by
  apply StableLevyM1CompletedGraph.ext
  simp [stableLevyM1GraphFiberPoint,stableLevyM1GraphLeft]

theorem stableLevyM1GraphFiberPoint_one (x : StableLevyJ1Path) (t : StableLevyJ1Time) :
    stableLevyM1GraphFiberPoint x t 1 = stableLevyM1GraphCurrent x t := by
  apply StableLevyM1CompletedGraph.ext
  simp [stableLevyM1GraphFiberPoint,stableLevyM1GraphCurrent]

theorem stableLevyM1GraphFiberPoint_mono (x : StableLevyJ1Path) (t : StableLevyJ1Time) :
    Monotone (stableLevyM1GraphFiberPoint x t) := by
  intro θ η h
  apply (stableLevyM1Graph_le_iff x _ _).mpr
  right
  refine ⟨rfl,?_⟩
  change stableLevyM1GraphOrientation x t ((1-θ.val)*stableLevyM1LeftValue x t+θ.val*x.val t) ≤
    stableLevyM1GraphOrientation x t ((1-η.val)*stableLevyM1LeftValue x t+η.val*x.val t)
  unfold stableLevyM1GraphOrientation
  have hh : θ.val ≤ η.val := h
  split_ifs with hab <;> nlinarith

theorem stableLevyM1GraphFiberPoint_covers (x : StableLevyJ1Path) (q : StableLevyM1CompletedGraph x) :
    ∃ θ : StableLevyJ1Time,stableLevyM1GraphFiberPoint x q.val.1 θ = q := by
  let a := stableLevyM1LeftValue x q.val.1
  let b := x.val q.val.1
  let z := q.val.2
  have hb : min a b ≤ z ∧ z ≤ max a b := q.property
  by_cases he : a = b
  · have hz : z = a := by
      rw [← he,min_self,max_self] at hb
      exact le_antisymm hb.2 hb.1
    refine ⟨0,?_⟩
    apply StableLevyM1CompletedGraph.ext
    apply Prod.ext (show (stableLevyM1GraphFiberPoint x q.val.1 _).val.1 = q.val.1 from rfl)
    change (1-(0 : ℝ))*a+0*b = z
    simp only [sub_zero,one_mul,zero_mul,add_zero]
    exact hz.symm
  · have hne : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    have hθ : 0 ≤ (z-a)/(b-a) ∧ (z-a)/(b-a) ≤ 1 := by
      rcases lt_or_gt_of_ne he with hab | hab
      · rw [min_eq_left hab.le,max_eq_right hab.le] at hb
        constructor
        · exact div_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hab.le)
        · apply (div_le_one (sub_pos.mpr hab)).mpr
          linarith [hb.2]
      · rw [min_eq_right hab.le,max_eq_left hab.le] at hb
        constructor
        · exact div_nonneg_of_nonpos (sub_nonpos.mpr hb.2) (sub_nonpos.mpr hab.le)
        · apply (div_le_one_of_neg (sub_neg.mpr hab)).mpr
          linarith [hb.1]
    refine ⟨⟨(z-a)/(b-a),hθ⟩,?_⟩
    apply StableLevyM1CompletedGraph.ext
    apply Prod.ext (show (stableLevyM1GraphFiberPoint x q.val.1 _).val.1 = q.val.1 from rfl)
    change (1-(z-a)/(b-a))*a+((z-a)/(b-a))*b = z
    field_simp
    <;> nlinarith

end ProSto.Basics
