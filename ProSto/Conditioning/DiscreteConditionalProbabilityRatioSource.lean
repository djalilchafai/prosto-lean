import Mathlib

/-! The elementary discrete conditional-probability formula illustrated in
`ch-conditionnement.tex:claim-65-29` (lines 65–67). We keep the original
probability space and represent conditioning on `{Y = y}` by Mathlib's
restriction-and-renormalization measure. The positive-mass hypothesis makes
that conditional measure a probability measure. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- Conditioning on a positive-probability level set of `Y` is restriction
and renormalization, and the conditional probability of `{X = x}` is the
joint probability divided by the conditioning probability. -/
theorem discrete_conditional_probability_ratio_source
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (x y : ℝ) (hy : 0 < P {ω | Y ω = y}) :
    MeasurableSet {ω | X ω = x} ∧
      IsProbabilityMeasure (P[| {ω | Y ω = y}]) ∧
      P[{ω | X ω = x} | {ω | Y ω = y}] =
        P {ω | X ω = x ∧ Y ω = y} / P {ω | Y ω = y} := by
  have hB : MeasurableSet {ω | Y ω = y} :=
    measurableSet_eq_fun hY measurable_const
  have hA : MeasurableSet {ω | X ω = x} :=
    measurableSet_eq_fun hX measurable_const
  constructor
  · exact hA
  constructor
  · exact cond_isProbabilityMeasure (ne_of_gt hy)
  · calc
      P[{ω | X ω = x} | {ω | Y ω = y}] =
          (P {ω | Y ω = y})⁻¹ *
            P ({ω | Y ω = y} ∩ {ω | X ω = x}) :=
        cond_apply hB P {ω | X ω = x}
      _ = P {ω | X ω = x ∧ Y ω = y} / P {ω | Y ω = y} := by
        rw [ENNReal.div_eq_inv_mul]
        apply congrArg (fun z : ℝ≥0∞ =>
          (P {ω | Y ω = y})⁻¹ * z)
        congr 1
        ext ω
        simp [and_comm]

end ProSto.Conditioning
