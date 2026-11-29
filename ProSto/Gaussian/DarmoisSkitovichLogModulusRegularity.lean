import ProSto.Gaussian.DarmoisSkitovichLocalLogEquation

/-! Regularity and symmetry available without moments for the logarithmic
modulus of a genuine probability characteristic function. Prerequisites only. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovichLogModulus_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    darmoisSkitovichLogModulus μ 0 = 0 := by
  simp [darmoisSkitovichLogModulus]

theorem darmoisSkitovichLogModulus_even (μ : Measure ℝ) (t : ℝ) :
    darmoisSkitovichLogModulus μ (-t) = darmoisSkitovichLogModulus μ t := by
  simp [darmoisSkitovichLogModulus, charFun_neg]

theorem darmoisSkitovichLogModulus_nonpos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) : darmoisSkitovichLogModulus μ t ≤ 0 :=
  Real.log_nonpos (norm_nonneg _) (norm_charFun_le_one t)

theorem darmoisSkitovichLogModulus_continuousAt_zero
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ContinuousAt (darmoisSkitovichLogModulus μ) 0 := by
  apply continuous_charFun.continuousAt.norm.log
  simp

end ProSto.Gaussian
