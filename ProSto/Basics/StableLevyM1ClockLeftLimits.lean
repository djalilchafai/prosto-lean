import ProSto.Basics.StableLevyM1ClockOrderBounds

/-! Left and right clock values at actual listed knots are derived from
the uniformly summable Heaviside series. The left clock uses strict cuts. -/
open Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyM1ClockBeforeAtom (u : ℕ → ℝ≥0) (j : ℕ) (t : ℝ≥0) : ℝ :=
  stableLevyM1ClockWeight j*(if u j < t then 1 else 0)

theorem stableLevyM1ClockBeforeAtom_bound (u : ℕ → ℝ≥0) (j : ℕ) (t : ℝ≥0) :
    ‖stableLevyM1ClockBeforeAtom u j t‖ ≤ stableLevyM1ClockWeight j := by
  unfold stableLevyM1ClockBeforeAtom
  split_ifs <;> simp [Real.norm_eq_abs,abs_of_pos (stableLevyM1ClockWeight_pos j),le_of_lt (stableLevyM1ClockWeight_pos j)]

theorem stableLevyM1ClockBeforeAtom_summable (u : ℕ → ℝ≥0) (t : ℝ≥0) :
    Summable (fun j => stableLevyM1ClockBeforeAtom u j t) :=
  Summable.of_norm_bounded stableLevyM1ClockWeight_summable (stableLevyM1ClockBeforeAtom_bound u · t)

def stableLevyM1ClockMinus (u : ℕ → ℝ≥0) (t : ℝ≥0) : ℝ :=
  ((t : ℝ)+∑' j,stableLevyM1ClockBeforeAtom u j t)/2

theorem stableLevyM1ClockAtom_left_tendsto (u : ℕ → ℝ≥0) (j : ℕ) (t : ℝ≥0) :
    Tendsto (stableLevyM1ClockAtom u j) (𝓝[<] t) (𝓝 (stableLevyM1ClockBeforeAtom u j t)) := by
  by_cases hu : u j < t
  · apply tendsto_const_nhds.congr'
    filter_upwards [(eventually_gt_nhds hu).filter_mono nhdsWithin_le_nhds] with s hs
    simp only [stableLevyM1ClockAtom,stableLevyLocalJ1CutJump,stableLevyM1ClockBeforeAtom,
      ite_eq_right (not_lt.mpr hs.le),ite_eq_left hu]
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsu : s < u j := hs.trans_le (not_lt.mp hu)
    simp only [stableLevyM1ClockAtom,stableLevyLocalJ1CutJump,stableLevyM1ClockBeforeAtom,
      ite_eq_left hsu,ite_eq_right hu]

theorem stableLevyM1ClockPlus_left_tendsto (u : ℕ → ℝ≥0) (t : ℝ≥0) :
    Tendsto (stableLevyM1ClockPlus u) (𝓝[<] t) (𝓝 (stableLevyM1ClockMinus u t)) := by
  have hh := tendsto_tsum_of_dominated_convergence stableLevyM1ClockWeight_summable
    (fun j => stableLevyM1ClockAtom_left_tendsto u j t)
    (Eventually.of_forall (fun s j => stableLevyM1ClockAtom_bound u j s))
  exact (NNReal.continuous_coe.continuousWithinAt.tendsto.add hh).div_const 2

theorem stableLevyM1ClockMinus_zero (u : ℕ → ℝ≥0) : stableLevyM1ClockMinus u 0 = 0 := by
  have he : (fun j => stableLevyM1ClockBeforeAtom u j 0) = fun _ : ℕ => (0 : ℝ) := by
    funext j
    simp [stableLevyM1ClockBeforeAtom]
  simp only [stableLevyM1ClockMinus,he,tsum_zero,NNReal.coe_zero,add_zero,zero_div]

theorem stableLevyM1ClockPlus_leftLim (u : ℕ → ℝ≥0) (hu : ∀ j,0 < u j) (t : ℝ≥0) :
    (stableLevyM1ClockPlus u).leftLim t = stableLevyM1ClockMinus u t := by
  by_cases ht : t = 0
  · subst t
    rw [leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => bot_le),
      stableLevyM1ClockPlus_zero u hu,stableLevyM1ClockMinus_zero]
  · haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,pos_iff_ne_zero.mpr ht⟩
    exact leftLim_eq_of_tendsto (stableLevyM1ClockPlus_left_tendsto u t)

end ProSto.Basics
