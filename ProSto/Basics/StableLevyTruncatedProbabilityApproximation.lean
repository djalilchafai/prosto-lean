import ProSto.Basics.StableLevyCenteredCompoundPoissonLaw
import ProSto.Basics.StableLevyTruncatedExponent

/-! Actual probability approximations to the asymmetric Lévy exponent,
with both the jump intensity and its compensation derived from the
truncated power-law measure. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyTruncatedIntensity (α p ε : ℝ) : ℝ≥0 :=
  (stableLevyTruncatedJumpMeasure α p ε Set.univ).toNNReal

def stableLevyTruncatedProbabilityApproximation (α p ε : ℝ) : Measure ℝ :=
  stableLevyCenteredCompoundPoissonLaw (stableLevyTruncatedJumpLaw α p ε)
    (stableLevyTruncatedIntensity α p ε)

theorem stableLevyTruncatedJumpLaw_recover_measure (α p ε : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    stableLevyTruncatedIntensity α p ε • stableLevyTruncatedJumpLaw α p ε =
      stableLevyTruncatedJumpMeasure α p ε := by
  have hm : stableLevyTruncatedJumpMeasure α p ε univ ≠ ⊤ := by
    rw [stableLevyTruncatedJumpMeasure_mass α p ε hα hp0 hp1 hε]
    exact ENNReal.ofReal_ne_top
  have hz : stableLevyTruncatedJumpMeasure α p ε univ ≠ 0 := by
    rw [stableLevyTruncatedJumpMeasure_mass α p ε hα hp0 hp1 hε]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos hε _))
  rw [← Measure.coe_nnreal_smul,stableLevyTruncatedIntensity,ENNReal.coe_toNNReal hm,
    stableLevyTruncatedJumpLaw,smul_smul,ENNReal.mul_inv_cancel hz hm,one_smul]

theorem stableLevyTruncatedProbabilityApproximation_probability (α p ε : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    IsProbabilityMeasure (stableLevyTruncatedProbabilityApproximation α p ε) := by
  letI := stableLevyTruncatedJumpLaw_probability α p ε hα hp0 hp1 hε
  unfold stableLevyTruncatedProbabilityApproximation
  infer_instance

theorem stableLevyTruncatedProbabilityApproximation_characteristic (α p ε t : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    charFun (stableLevyTruncatedProbabilityApproximation α p ε) t =
      Complex.exp (stableLevyTruncatedExponent α p ε t) := by
  letI := stableLevyTruncatedJumpLaw_probability α p ε hα hp0 hp1 hε
  rw [stableLevyTruncatedProbabilityApproximation,
    stableLevyCenteredCompoundPoissonLaw_characteristic]
  congr 1
  unfold stableLevyTruncatedExponent
  rw [← stableLevyTruncatedJumpLaw_recover_measure α p ε hα hp0 hp1 hε,
    integral_smul_nnreal_measure]
  simp only [NNReal.smul_def,Complex.real_smul]

end ProSto.Basics
