import Mathlib.Probability.Distributions.Exponential

/-!
# Identifying a law from its exponential survival tails

Source: the final identification step in the proof of Lemma `expmem` in
`ch-poisson.tex`. Agreement of survival tails gives agreement on `Iic a`:
for `a < 0`, both measures give mass zero by the support condition and the
exponential CDF; for `a ≥ 0`, take complements of `Ioi a`. Extensionality on
`Iic` then identifies the probability measures.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace ProSto.Poisson.ExponentialLawFromSurvival

set_option linter.style.haveILetI false in
/-- A probability measure supported on the nonnegative half-line is the
exponential measure when its nonnegative survival tails agree with those of
that exponential measure. -/
theorem eq_expMeasure_of_survival_tails
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (supported_on_nonneg : μ (Iio 0) = 0)
    (rate : ℝ) (hrate : 0 < rate)
    (tails_agree : ∀ t, 0 ≤ t →
      μ (Ioi t) = ProbabilityTheory.expMeasure rate (Ioi t)) :
    μ = ProbabilityTheory.expMeasure rate := by
  let ν : Measure ℝ := ProbabilityTheory.expMeasure rate
  have hν_probability : IsProbabilityMeasure ν := by
    dsimp [ν]
    exact ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  letI : IsProbabilityMeasure ν := hν_probability

  have icc_agree : ∀ a : ℝ, μ (Iic a) = ν (Iic a) := by
    intro a
    by_cases ha : a < 0
    · have μ_left_tail_zero : μ (Iic a) = 0 := by
        apply measure_mono_null _ supported_on_nonneg
        intro x hx
        change x ≤ a at hx
        exact lt_of_le_of_lt hx ha
      have ν_left_tail_zero : ν (Iic a) = 0 := by
        have hcdf : ProbabilityTheory.cdf ν a = 0 := by
          rw [show ν = ProbabilityTheory.expMeasure rate by rfl,
            ProbabilityTheory.cdf_expMeasure_eq hrate a]
          split_ifs with h
          · exact False.elim ((not_le_of_gt ha) h)
          · rfl
        rw [← ProbabilityTheory.ofReal_cdf ν a, hcdf]
        simp
      rw [μ_left_tail_zero, ν_left_tail_zero]
    · have ha_nonneg : 0 ≤ a := le_of_not_gt ha
      have complement_Ioi : Iic a = (Ioi a)ᶜ := by
        ext x
        simp only [mem_Iic, mem_compl_iff, mem_Ioi]
        constructor <;> intro h <;> linarith
      calc
        μ (Iic a) = μ (Ioi a)ᶜ := by rw [complement_Ioi]
        _ = μ Set.univ - μ (Ioi a) :=
          measure_compl measurableSet_Ioi (measure_ne_top μ (Ioi a))
        _ = ν Set.univ - ν (Ioi a) := by
          rw [measure_univ, measure_univ, tails_agree a ha_nonneg]
        _ = ν (Ioi a)ᶜ := by
          symm
          exact measure_compl measurableSet_Ioi (measure_ne_top ν (Ioi a))
        _ = ν (Iic a) := by rw [← complement_Ioi]

  exact Measure.ext_of_Iic μ ν icc_agree

end ProSto.Poisson.ExponentialLawFromSurvival
