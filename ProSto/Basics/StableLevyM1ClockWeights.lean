import ProSto.Basics.StableLevyM1GraphUniformBounds
import ProSto.Basics.StableLevyLocalJ1FiniteJumpPaths
import ProSto.Basics.StableLevyCadlagSummableSeries

/-! Positive summable weights for an actual common graph clock. Every
listed positive knot receives a nonzero amount of clock time; repetitions
are allowed and combine their weights. -/
open Set Filter Function
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyM1ClockWeight (j : ℕ) : ℝ := (1/2 : ℝ)^(j+1)

theorem stableLevyM1ClockWeight_pos (j : ℕ) : 0 < stableLevyM1ClockWeight j := by
  unfold stableLevyM1ClockWeight
  positivity

theorem stableLevyM1ClockWeight_summable : Summable stableLevyM1ClockWeight := by
  change Summable (fun j : ℕ => (1/2 : ℝ)^(j+1))
  simpa only [pow_succ] using
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)).mul_right (1/2)

theorem stableLevyM1ClockWeight_tsum : ∑' j,stableLevyM1ClockWeight j = 1 := by
  simp only [stableLevyM1ClockWeight,pow_succ,tsum_mul_right]
  rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)]
  norm_num

def stableLevyM1ClockAtom (u : ℕ → ℝ≥0) (j : ℕ) (t : ℝ≥0) : ℝ :=
  stableLevyM1ClockWeight j*stableLevyLocalJ1CutJump (u j) t

theorem stableLevyM1ClockAtom_bound (u : ℕ → ℝ≥0) (j : ℕ) (t : ℝ≥0) :
    ‖stableLevyM1ClockAtom u j t‖ ≤ stableLevyM1ClockWeight j := by
  unfold stableLevyM1ClockAtom stableLevyLocalJ1CutJump
  split_ifs <;> simp [Real.norm_eq_abs,abs_of_pos (stableLevyM1ClockWeight_pos j),le_of_lt (stableLevyM1ClockWeight_pos j)]

theorem stableLevyM1ClockAtom_summable (u : ℕ → ℝ≥0) (t : ℝ≥0) :
    Summable (fun j => stableLevyM1ClockAtom u j t) :=
  Summable.of_norm_bounded stableLevyM1ClockWeight_summable (stableLevyM1ClockAtom_bound u · t)

def stableLevyM1ClockPlus (u : ℕ → ℝ≥0) (t : ℝ≥0) : ℝ :=
  ((t : ℝ)+∑' j,stableLevyM1ClockAtom u j t)/2

theorem stableLevyM1ClockPlus_isCadlag (u : ℕ → ℝ≥0) : IsCadlag (stableLevyM1ClockPlus u) := by
  have hs : IsCadlag (fun t => ∑' j,stableLevyM1ClockAtom u j t) := by
    apply stableLevy_cadlag_tsum_of_compact_summable_bound
    · intro j
      exact (stableLevyLocalJ1CutJump_isCadlag (u j)).const_smul (stableLevyM1ClockWeight j)
    · intro T
      exact ⟨stableLevyM1ClockWeight,stableLevyM1ClockWeight_summable,fun j t ht => stableLevyM1ClockAtom_bound u j t⟩
  have hh := (NNReal.continuous_coe.isCadlag).continuous_comp₂ hs continuous_add
  convert hh.const_smul (1/2 : ℝ) using 1
  funext t
  change ((t : ℝ)+∑' j,stableLevyM1ClockAtom u j t)/2 = (1/2)*((t : ℝ)+∑' j,stableLevyM1ClockAtom u j t)
  ring

end ProSto.Basics
