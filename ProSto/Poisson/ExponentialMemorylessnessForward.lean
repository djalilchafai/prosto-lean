import Mathlib.Probability.Distributions.Exponential

/-!
# Exponential survival tails give memorylessness

Source: `ch-poisson.tex`, Lemma `expmem`, proof lines 171–176. The course
computes the conditional tail as the quotient of the tails at `t+s` and `t`.
This module derives the survival formula from Mathlib's exponential CDF and
then performs that quotient computation explicitly.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace ProSto.Poisson.ExponentialMemorylessnessForward

/-- The survival probability of an exponential law, obtained from its CDF. -/
theorem expMeasure_tail {rate t : ℝ} (hrate : 0 < rate) (ht : 0 ≤ t) :
    expMeasure rate (Ioi t) = ENNReal.ofReal (Real.exp (-(rate * t))) := by
  have hprob : IsProbabilityMeasure (expMeasure rate) :=
    isProbabilityMeasure_expMeasure hrate
  have hcdf := cdf_expMeasure_eq hrate t
  have hIic : expMeasure rate (Iic t) = ENNReal.ofReal (1 - Real.exp (-(rate * t))) := by
    rw [← ofReal_cdf (expMeasure rate) t, hcdf]
    simp [ht]
  have hcomp : Ioi t = (Iic t)ᶜ := by
    ext x
    simp
  rw [hcomp, measure_compl measurableSet_Iic (ne_of_lt (measure_lt_top _ _))]
  rw [hprob.measure_univ, hIic]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub]
  · congr 1
    ring
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hrate, ht]))

/-- Under an exponential law with positive rate, the conditional tail above
`t` is the original tail at `s`. The quotient is exactly the calculation in
the text; `t+s` represents the event `X-t>s` when conditioning on `X>t`. -/
theorem conditional_tail_quotient {rate s t : ℝ}
    (hrate : 0 < rate) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 < (expMeasure rate (Ioi t)).toReal ∧
      (expMeasure rate (Ioi (t + s))).toReal /
        (expMeasure rate (Ioi t)).toReal = Real.exp (-(rate * s)) := by
  constructor
  · rw [expMeasure_tail hrate ht, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    exact Real.exp_pos _
  · rw [expMeasure_tail hrate (by linarith), expMeasure_tail hrate ht]
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    have hsplit : -(rate * (t + s)) = -(rate * t) + -(rate * s) := by ring
    rw [hsplit, Real.exp_add]
    field_simp

end ProSto.Poisson.ExponentialMemorylessnessForward
