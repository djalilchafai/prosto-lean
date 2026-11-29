import ProSto.Brownian.BrownianNowhereDifferentiableBadGrid

/-! Deterministic bridge from a putative finite right Lipschitz bound at ANY
point to the actual countable three-increment grid events. This step handles
random exceptional point locations and the boundary s0 directly. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def BrownianNowhereRightLipschitzAt (f : ℝ≥0 → ℝ) (s : ℝ≥0) : Prop :=
  ∃ C : ℕ, ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ≥0, s≤t → (t : ℝ)-(s : ℝ)<δ →
    |f t-f s|≤(C : ℝ)*((t : ℝ)-(s : ℝ))

lemma brownianNowhere_cell_clock_bounds (m : ℕ) (s : ℝ≥0) (i : Fin 4) :
    (s : ℝ)≤(brownianNowhereClock m (brownianNowhereCell m s) i : ℝ) ∧
    (brownianNowhereClock m (brownianNowhereCell m s) i : ℝ)-(s : ℝ)≤4*brownianNowhereMesh m := by
  have hb := brownianNowhereCell_bounds m s
  have hh : (0 : ℝ)<brownianNowhereMesh m := brownianNowhereMesh_pos m
  have hi : (i.val : ℝ)≤3 := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have he : (brownianNowhereClock m (brownianNowhereCell m s) i : ℝ)=
      ((brownianNowhereCell m s : ℝ)+(i.val : ℝ)+1)*brownianNowhereMesh m := by
    simp [brownianNowhereClock,brownianNowhereGrid]
  rw [he]
  constructor
  · nlinarith [mul_nonneg (Nat.cast_nonneg i.val) hh.le]
  · nlinarith [mul_le_mul_of_nonneg_right hi hh.le]

lemma brownianNowhere_point_bound_triple
    (f : ℝ≥0 → ℝ) (s : ℝ≥0) (C m : ℕ) (δ : ℝ)
    (hδ : 4*(brownianNowhereMesh m : ℝ)<δ)
    (hb : ∀ t : ℝ≥0, s≤t → (t : ℝ)-(s : ℝ)<δ → |f t-f s|≤(C : ℝ)*((t : ℝ)-(s : ℝ))) :
    ∀ i : Fin 3,
      |f (brownianNowhereClock m (brownianNowhereCell m s) i.succ)-
        f (brownianNowhereClock m (brownianNowhereCell m s) i.castSucc)|≤8*(C : ℝ)*brownianNowhereMesh m := by
  have hi (j : Fin 4) :
      |f (brownianNowhereClock m (brownianNowhereCell m s) j)-f s|≤(C : ℝ)*(4*brownianNowhereMesh m) := by
    have hc := brownianNowhere_cell_clock_bounds m s j
    exact (hb _ (by exact_mod_cast hc.1) (hc.2.trans_lt hδ)).trans
      (mul_le_mul_of_nonneg_left hc.2 (Nat.cast_nonneg C))
  intro i
  have ht := abs_sub_le (f (brownianNowhereClock m (brownianNowhereCell m s) i.succ))
    (f s) (f (brownianNowhereClock m (brownianNowhereCell m s) i.castSucc))
  rw [abs_sub_comm (f s)] at ht
  exact ht.trans (by nlinarith [hi i.succ,hi i.castSucc])

lemma brownianNowhere_point_bound_forces_bad_grid
    {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ≥0) (K C : ℕ) (δ : ℝ)
    (hK : s≤K) (hδ : 0<δ)
    (hb : ∀ t : ℝ≥0, s≤t → (t : ℝ)-(s : ℝ)<δ → |B t ω-B s ω|≤(C : ℝ)*((t : ℝ)-(s : ℝ))) :
    ∀ᶠ m in atTop, ω∈brownianNowhereBadGrid B K C m := by
  have hh : Tendsto (fun m => 4*(brownianNowhereMesh m : ℝ)) atTop (𝓝 0) := by
    simpa using brownianNowhereMesh_tendsto.const_mul 4
  filter_upwards [hh.eventually (gt_mem_nhds hδ)] with m hm
  change ω∈⋃ k∈Finset.range (K*brownianNowhereCount m+1), brownianNowhereTripleEvent B C m k
  refine mem_iUnion.mpr ⟨brownianNowhereCell m s,mem_iUnion.mpr ⟨?_,?_⟩⟩
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (brownianNowhereCell_count_bound m K s hK))
  · exact brownianNowhere_point_bound_triple (fun t => B t ω) s C m δ hm hb

end ProSto.Brownian
