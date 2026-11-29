import ProSto.Basics.StableLevyM1OriginalStepFiniteHorizonLimit

/-! Positive value scaling transports the actual ordered completed graph.
This supports physical-time local M1 metrics without a supplied scaling
or graph-law contract. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableLevyM1ValueScale (c : ℝ) (x : StableLevyJ1Path) : StableLevyJ1Path :=
  ⟨fun t => c*x.val t,IsCadlag.const.continuous_comp₂ x.cadlag continuous_mul⟩

theorem stableLevyM1ValueScale_left_value (c : ℝ) (x : StableLevyJ1Path) (t : StableLevyJ1Time) :
    stableLevyM1LeftValue (stableLevyM1ValueScale c x) t = c*stableLevyM1LeftValue x t := by
  by_cases ht : t = 0
  · subst t
    rw [stableLevyM1LeftValue_zero,stableLevyM1LeftValue_zero]
    rfl
  · haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,lt_of_le_of_ne bot_le (fun he => ht he.symm)⟩
    exact leftLim_eq_of_tendsto ((x.cadlag.tendsto_nhdsLT_leftLim t).const_mul c)

def stableLevyM1GraphValueScale (c : ℝ) (hc : 0 < c) (x : StableLevyJ1Path)
    (q : StableLevyM1CompletedGraph x) : StableLevyM1CompletedGraph (stableLevyM1ValueScale c x) :=
  ⟨(q.val.1,c*q.val.2),by
    change min (stableLevyM1LeftValue (stableLevyM1ValueScale c x) q.val.1) (c*x.val q.val.1) ≤ c*q.val.2 ∧
      c*q.val.2 ≤ max (stableLevyM1LeftValue (stableLevyM1ValueScale c x) q.val.1) (c*x.val q.val.1)
    rw [stableLevyM1ValueScale_left_value,← mul_min_of_nonneg _ _ hc.le,← mul_max_of_nonneg _ _ hc.le]
    exact ⟨mul_le_mul_of_nonneg_left q.property.1 hc.le,mul_le_mul_of_nonneg_left q.property.2 hc.le⟩⟩

theorem stableLevyM1GraphValueScale_mono (c : ℝ) (hc : 0 < c) (x : StableLevyJ1Path) :
    Monotone (stableLevyM1GraphValueScale c hc x) := by
  intro q r hqr
  rcases (stableLevyM1Graph_le_iff x q r).mp hqr with ht | ⟨ht,hv⟩
  · exact (stableLevyM1Graph_le_iff _ _ _).mpr (Or.inl ht)
  · apply (stableLevyM1Graph_le_iff _ _ _).mpr
    right
    refine ⟨ht,?_⟩
    change stableLevyM1GraphOrientation (stableLevyM1ValueScale c x) q.val.1 (c*q.val.2) ≤
      stableLevyM1GraphOrientation (stableLevyM1ValueScale c x) r.val.1 (c*r.val.2)
    unfold stableLevyM1GraphOrientation at hv ⊢
    rw [stableLevyM1ValueScale_left_value,stableLevyM1ValueScale_left_value]
    change (if c*stableLevyM1LeftValue x q.val.1 ≤ c*x.val q.val.1 then c*q.val.2 else -(c*q.val.2)) ≤
      (if c*stableLevyM1LeftValue x r.val.1 ≤ c*x.val r.val.1 then c*r.val.2 else -(c*r.val.2))
    simp only [mul_le_mul_iff_right₀ hc]
    rw [← ht] at hv ⊢
    split_ifs at hv ⊢ with hab
    · exact mul_le_mul_of_nonneg_left hv hc.le
    · simpa only [mul_neg] using mul_le_mul_of_nonneg_left hv hc.le

theorem stableLevyM1GraphValueScale_surjective (c : ℝ) (hc : 0 < c) (x : StableLevyJ1Path) :
    Surjective (stableLevyM1GraphValueScale c hc x) := by
  intro q
  let r : StableLevyM1CompletedGraph x := ⟨(q.val.1,q.val.2/c),by
    have hh := q.property
    change min (stableLevyM1LeftValue (stableLevyM1ValueScale c x) q.val.1) (c*x.val q.val.1) ≤ q.val.2 ∧
      q.val.2 ≤ max (stableLevyM1LeftValue (stableLevyM1ValueScale c x) q.val.1) (c*x.val q.val.1) at hh
    rw [stableLevyM1ValueScale_left_value,← mul_min_of_nonneg _ _ hc.le,← mul_max_of_nonneg _ _ hc.le] at hh
    exact ⟨(le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hh.1),
      (div_le_iff₀ hc).mpr (by simpa only [mul_comm] using hh.2)⟩⟩
  refine ⟨r,?_⟩
  apply StableLevyM1CompletedGraph.ext
  change (q.val.1,c*(q.val.2/c)) = q.val
  rw [mul_div_cancel₀ _ hc.ne']

end ProSto.Basics
