import ProSto.Basics.StableLevyM1GraphFibers

/-! Actual completed graphs inherit boundedness and uniform approximation
from their cadlag functions, including left endpoints of vertical segments.
Same-time same-progress graph matching preserves the graph order. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1LeftValue_norm_bound (x : StableLevyJ1Path) (C : ℝ)
    (hb : ∀ t,‖x.val t‖ ≤ C) (t : StableLevyJ1Time) : ‖stableLevyM1LeftValue x t‖ ≤ C := by
  exact (isClosed_le continuous_norm continuous_const).mem_of_mapClusterPt
    (mapClusterPt_leftLim x.val t) (Eventually.of_forall (fun s => hb s))

theorem stableLevyM1Graph_bounded (x : StableLevyJ1Path) :
    ∃ C > 0,∀ q : StableLevyM1CompletedGraph x,|q.val.2| ≤ C := by
  obtain ⟨C,hC,hb⟩ := stableLevyJ1Path_bounded x
  refine ⟨C,hC,fun q => ?_⟩
  have hl := stableLevyM1LeftValue_norm_bound x C hb q.val.1
  have hr := hb q.val.1
  rw [Real.norm_eq_abs,abs_le] at hl hr
  have hq := q.property
  change min (stableLevyM1LeftValue x q.val.1) (x.val q.val.1) ≤ q.val.2 ∧
    q.val.2 ≤ max (stableLevyM1LeftValue x q.val.1) (x.val q.val.1) at hq
  apply abs_le.mpr
  constructor
  · exact (le_min hl.1 hr.1).trans hq.1
  · exact hq.2.trans (max_le hl.2 hr.2)

theorem stableLevyM1LeftValue_dist_bound (x y : StableLevyJ1Path) (ε : ℝ)
    (hb : ∀ t,dist (x.val t) (y.val t) ≤ ε) (t : StableLevyJ1Time) :
    dist (stableLevyM1LeftValue x t) (stableLevyM1LeftValue y t) ≤ ε := by
  by_cases ht : t = 0
  · subst t
    rw [stableLevyM1LeftValue_zero,stableLevyM1LeftValue_zero]
    exact hb 0
  · have hp : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
    haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hp⟩
    exact le_of_tendsto ((x.cadlag.tendsto_nhdsLT_leftLim t).dist
      (y.cadlag.tendsto_nhdsLT_leftLim t)) (Eventually.of_forall hb)

theorem stableLevyM1GraphFiberPoint_dist_bound (x y : StableLevyJ1Path) (ε : ℝ)
    (hb : ∀ t,dist (x.val t) (y.val t) ≤ ε) (t θ : StableLevyJ1Time) :
    dist (stableLevyM1GraphFiberPoint x t θ).val.2
      (stableLevyM1GraphFiberPoint y t θ).val.2 ≤ ε := by
  have hl := stableLevyM1LeftValue_dist_bound x y ε hb t
  have hr := hb t
  have hθ0 : 0 ≤ θ.val := θ.property.1
  have hθ1 : 0 ≤ 1-θ.val := sub_nonneg.mpr θ.property.2
  change dist ((1-θ.val)*stableLevyM1LeftValue x t+θ.val*x.val t)
    ((1-θ.val)*stableLevyM1LeftValue y t+θ.val*y.val t) ≤ ε
  rw [Real.dist_eq] at hl hr ⊢
  have he : (1-θ.val)*stableLevyM1LeftValue x t+θ.val*x.val t-
      ((1-θ.val)*stableLevyM1LeftValue y t+θ.val*y.val t) =
      (1-θ.val)*(stableLevyM1LeftValue x t-stableLevyM1LeftValue y t)+θ.val*(x.val t-y.val t) := by ring
  rw [he]
  calc
    _ ≤ |(1-θ.val)*(stableLevyM1LeftValue x t-stableLevyM1LeftValue y t)|+|θ.val*(x.val t-y.val t)| := abs_add_le _ _
    _ = (1-θ.val)*|stableLevyM1LeftValue x t-stableLevyM1LeftValue y t|+θ.val*|x.val t-y.val t| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hθ1,abs_of_nonneg hθ0]
    _ ≤ (1-θ.val)*ε+θ.val*ε := add_le_add (mul_le_mul_of_nonneg_left hl hθ1) (mul_le_mul_of_nonneg_left hr hθ0)
    _ = ε := by ring

end ProSto.Basics
