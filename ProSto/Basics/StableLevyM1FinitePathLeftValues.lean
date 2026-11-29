import ProSto.Basics.StableLevyM1GraphClockRamps

/-! Left values of actual finite marked-jump paths, with all ties and
terminal jumps retained. Positive knots preserve the no-initial-jump
convention of the completed graph. -/
open Set Filter Function
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyM1FinitePath {ι : Type*} [Fintype ι] (c : ℝ) (r : ι → StableLevyJ1Time) (z : ι → ℝ) : StableLevyJ1Path :=
  stableLevyJ1AddConstant c (stableLevyJ1FiniteJumpPath r z)

theorem stableLevyM1Cut_left_tendsto (r t : StableLevyJ1Time) :
    Tendsto (stableLevyJ1CutJump r) (𝓝[<] t) (𝓝 (if r < t then (1 : ℝ) else 0)) := by
  by_cases h : r < t
  · apply tendsto_const_nhds.congr'
    filter_upwards [(eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds] with s hs
    simp only [stableLevyJ1CutJump,ite_eq_right (not_lt.mpr hs.le),ite_eq_left h]
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [stableLevyJ1CutJump,ite_eq_left (hs.trans_le (not_lt.mp h)),ite_eq_right h]

theorem stableLevyM1FinitePath_left_value {ι : Type*} [Fintype ι]
    (c : ℝ) (r : ι → StableLevyJ1Time) (z : ι → ℝ) (hr : ∀ i,0 < r i) (t : StableLevyJ1Time) :
    stableLevyM1LeftValue (stableLevyM1FinitePath c r z) t =
      c+∑ i,z i*(if r i < t then 1 else 0) := by
  by_cases ht : t = 0
  · subst t
    rw [stableLevyM1LeftValue_zero]
    change c+∑ i,z i*stableLevyJ1CutJump (r i) 0 = _
    apply congrArg (c+·)
    apply Finset.sum_congr rfl
    intro i hi
    have hnot : ¬r i < 0 := not_lt.mpr bot_le
    simp only [stableLevyJ1CutJump,ite_eq_left (hr i),ite_eq_right hnot,mul_zero]
  · haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,lt_of_le_of_ne bot_le (Ne.symm ht)⟩
    apply leftLim_eq_of_tendsto
    have hh := tendsto_finsetSum Finset.univ (fun i hi => (stableLevyM1Cut_left_tendsto (r i) t).const_mul (z i))
    exact tendsto_const_nhds.add hh

end ProSto.Basics
