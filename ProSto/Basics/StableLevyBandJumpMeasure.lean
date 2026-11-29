import ProSto.Basics.StableLevyTruncatedJumpLaw
import ProSto.Basics.StableLevyTruncatedSecondMoment

/-! Actual finite annular bands of the asymmetric stable Levy measure.
Their positive rates and support are derived from the power-law tails. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyJumpBand (ε R : ℝ) : Set ℝ := {x | ε < |x|} \ {x | R < |x|}

theorem stableLevyJumpBand_measurable (ε R : ℝ) : MeasurableSet (stableLevyJumpBand ε R) := by
  exact (isOpen_lt continuous_const continuous_abs).measurableSet.diff
    (isOpen_lt continuous_const continuous_abs).measurableSet

def stableLevyBandJumpMeasure (α p ε R : ℝ) : Measure ℝ :=
  (stableLevyJumpMeasure α p).restrict (stableLevyJumpBand ε R)

theorem stableLevyBandJumpMeasure_finite (α p ε R : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    IsFiniteMeasure (stableLevyBandJumpMeasure α p ε R) := by
  constructor
  rw [stableLevyBandJumpMeasure,Measure.restrict_apply_univ]
  exact (measure_mono Set.sdiff_subset).trans_lt (stableLevyJumpMeasure_outside_finite α p ε hα hp0 hp1 hε)

theorem stableLevyBandJumpMeasure_mass_real (α p ε R : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (hεR : ε < R) :
    (stableLevyBandJumpMeasure α p ε R).real univ = ε^(-α)-R^(-α) := by
  have hs : {x : ℝ | R < |x|} ⊆ {x : ℝ | ε < |x|} := fun x hx => hεR.trans hx
  have htail (r : ℝ) (hr : 0 < r) : (stableLevyJumpMeasure α p).real {x : ℝ | r < |x|} = r^(-α) := by
    rw [measureReal_def,stableLevyJumpMeasure_absolute_tail α p r hα hp0 hp1 hr,
      ENNReal.toReal_ofReal (rpow_pos_of_pos hr _).le]
  rw [measureReal_def,stableLevyBandJumpMeasure,Measure.restrict_apply_univ]
  change (stableLevyJumpMeasure α p).real (stableLevyJumpBand ε R) = _
  rw [stableLevyJumpBand,measureReal_sdiff hs (isOpen_lt continuous_const continuous_abs).measurableSet
    (stableLevyJumpMeasure_outside_finite α p ε hα hp0 hp1 hε).ne,htail ε hε,htail R (hε.trans hεR)]

theorem stableLevyBandJumpMeasure_mass_positive (α p ε R : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (hεR : ε < R) :
    0 < (stableLevyBandJumpMeasure α p ε R).real univ := by
  rw [stableLevyBandJumpMeasure_mass_real α p ε R hα hp0 hp1 hε hεR]
  exact sub_pos.mpr (rpow_lt_rpow_of_neg hε hεR (neg_neg_of_pos hα))

theorem stableLevyBandJumpMeasure_support (α p ε R : ℝ) :
    ∀ᵐ x : ℝ ∂stableLevyBandJumpMeasure α p ε R, ε < |x| ∧ |x| ≤ R := by
  filter_upwards [ae_restrict_mem (stableLevyJumpBand_measurable ε R)] with x hx
  exact ⟨hx.1,not_lt.mp hx.2⟩

end ProSto.Basics
