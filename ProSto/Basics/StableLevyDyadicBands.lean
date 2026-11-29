import ProSto.Basics.StableLevyBandCompactMaximum
import Mathlib.Analysis.SpecificLimits.Basic

/-! Explicit dyadic annuli and summable energy scales for the small-jump
construction. Positivity includes both asymmetric-tail endpoint balances. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyDyadicRadius (j : ℕ) : ℝ := (1/2 : ℝ)^(j+1)

theorem stableLevyDyadicRadius_pos (j : ℕ) : 0 < stableLevyDyadicRadius j := pow_pos (by norm_num) _

theorem stableLevyDyadicRadius_lt (j : ℕ) : stableLevyDyadicRadius (j+1) < stableLevyDyadicRadius j := by
  unfold stableLevyDyadicRadius
  rw [pow_succ]
  nlinarith [pow_pos (show (0 : ℝ) < 1/2 by norm_num) (j+1)]

theorem stableLevyDyadicRadius_le_half (j : ℕ) : stableLevyDyadicRadius j ≤ 1/2 := by
  induction j with
  | zero => norm_num [stableLevyDyadicRadius]
  | succ j ih => exact (stableLevyDyadicRadius_lt j).le.trans ih

theorem stableLevyDyadicRadius_tendsto_zero : Tendsto stableLevyDyadicRadius atTop (𝓝 0) := by
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).comp (tendsto_add_atTop_nat 1)

theorem stableLevyDyadicRadius_rpow (q : ℝ) (j : ℕ) :
    (stableLevyDyadicRadius j)^q = ((1/2 : ℝ)^q)^(j+1) := by
  rw [stableLevyDyadicRadius,← Real.rpow_natCast_mul (by norm_num),mul_comm,
    Real.rpow_mul_natCast (by norm_num)]

theorem stableLevyDyadicRadius_rpow_summable (q : ℝ) (hq : 0 < q) :
    Summable (fun j => (stableLevyDyadicRadius j)^q) := by
  have hp : 0 < (1/2 : ℝ)^q := Real.rpow_pos_of_pos (by norm_num) _
  have hl : (1/2 : ℝ)^q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hq
  have hs := summable_geometric_of_abs_lt_one (by rw [abs_of_pos hp];exact hl)
  have hh := hs.mul_right ((1/2 : ℝ)^q)
  simpa only [stableLevyDyadicRadius_rpow,pow_succ] using hh

def stableLevyDyadicBandLaw (α p : ℝ) (j : ℕ) : Measure ℝ :=
  stableLevyBandJumpLaw α p (stableLevyDyadicRadius (j+1)) (stableLevyDyadicRadius j)

def stableLevyDyadicBandRate (α p : ℝ) (j : ℕ) : ℝ :=
  stableLevyBandJumpRate α p (stableLevyDyadicRadius (j+1)) (stableLevyDyadicRadius j)

theorem stableLevyDyadicBandLaw_probability (α p : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    IsProbabilityMeasure (stableLevyDyadicBandLaw α p j) :=
  stableLevyBandJumpLaw_probability α p _ _ hα hp0 hp1 (stableLevyDyadicRadius_pos _) (stableLevyDyadicRadius_lt _)

theorem stableLevyDyadicBandRate_positive (α p : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) : 0 < stableLevyDyadicBandRate α p j :=
  stableLevyBandJumpMeasure_mass_positive α p _ _ hα hp0 hp1 (stableLevyDyadicRadius_pos _) (stableLevyDyadicRadius_lt _)

end ProSto.Basics
