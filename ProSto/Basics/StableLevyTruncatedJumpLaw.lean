import ProSto.Basics.StableLevyCharacteristicContinuity

/-! Actual finite jump intensities and probability laws obtained by
discarding jumps below epsilon. Probability and nonvacuity are derived
from the power-law measure, without a supplied infinitely divisible law. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyTruncatedJumpMeasure (α p ε : ℝ) : Measure ℝ :=
  (stableLevyJumpMeasure α p).restrict {x : ℝ | ε < |x|}

def stableLevyTruncatedJumpLaw (α p ε : ℝ) : Measure ℝ :=
  (stableLevyTruncatedJumpMeasure α p ε Set.univ)⁻¹ •
    stableLevyTruncatedJumpMeasure α p ε

theorem stableLevyTruncatedJumpMeasure_mass (α p ε : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    stableLevyTruncatedJumpMeasure α p ε Set.univ = ENNReal.ofReal (ε^(-α)) := by
  rw [stableLevyTruncatedJumpMeasure,Measure.restrict_apply_univ]
  exact stableLevyJumpMeasure_absolute_tail α p ε hα hp0 hp1 hε

theorem stableLevyTruncatedJumpMeasure_finite (α p ε : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    IsFiniteMeasure (stableLevyTruncatedJumpMeasure α p ε) := by
  constructor
  rw [stableLevyTruncatedJumpMeasure_mass α p ε hα hp0 hp1 hε]
  exact ENNReal.ofReal_lt_top

theorem stableLevyTruncatedJumpLaw_probability (α p ε : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    IsProbabilityMeasure (stableLevyTruncatedJumpLaw α p ε) := by
  constructor
  rw [stableLevyTruncatedJumpLaw,Measure.smul_apply,smul_eq_mul,
    stableLevyTruncatedJumpMeasure_mass α p ε hα hp0 hp1 hε]
  exact ENNReal.inv_mul_cancel (by exact ne_of_gt (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos hε _)))
    ENNReal.ofReal_ne_top

theorem stableLevyTruncatedJumpLaw_support (α p ε : ℝ) :
    stableLevyTruncatedJumpLaw α p ε {x : ℝ | |x| ≤ ε} = 0 := by
  have hd : Disjoint {x : ℝ | |x| ≤ ε} {x : ℝ | ε < |x|} := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    change |x| ≤ ε at hx
    change ε < |x| at hy
    exact (not_lt.mpr hx) hy
  have hz : stableLevyTruncatedJumpMeasure α p ε {x : ℝ | |x| ≤ ε} = 0 := by
    rw [stableLevyTruncatedJumpMeasure,Measure.restrict_apply (by measurability)]
    change stableLevyJumpMeasure α p ({x : ℝ | |x| ≤ ε} ∩ {x : ℝ | ε < |x|}) = 0
    rw [Set.disjoint_iff_inter_eq_empty.mp hd,measure_empty]
  rw [stableLevyTruncatedJumpLaw,Measure.smul_apply,hz,smul_zero]

end ProSto.Basics
