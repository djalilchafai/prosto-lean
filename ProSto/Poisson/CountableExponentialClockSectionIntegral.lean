import ProSto.Poisson.CountableExponentialClockWinner
import ProSto.Poisson.CompetingExponentialClockIntegral

/-!
# Section integral after the countable survival-product limit

Source: the integral calculation in the countable case of `exp-compet`,
`ch-poisson.tex`, lines 1853–1867. This module evaluates the analytic section
once the other-clock survival product has been identified with its numerical
limit. The measure-theoretic identification of that section for a general
independent family remains separate.
-/

open MeasureTheory ProbabilityTheory Set

namespace ProSto.Poisson

/-- Integrating one clock's density against the limiting survival product of
the other clocks gives the joint-tail factor in the source proof. The product
is expressed as an infimum of finite products, matching the preceding
countable-product limit lemma. -/
theorem countable_exponential_section_integral
    (rate : ℝ) (otherRates : ℕ → ℝ) (t : ℝ)
    (hRate : 0 < rate)
    (hOther : ∀ i, 0 ≤ otherRates i)
    (hOtherSummable : Summable otherRates)
    (ht : 0 ≤ t) :
    (∫ s in Ioi t,
      rate * Real.exp (-rate * s) *
        (⨅ n, ∏ i ∈ Finset.range n, Real.exp (-otherRates i * s))) =
      Real.exp (-(rate + ∑' i, otherRates i) * t) *
        (rate / (rate + ∑' i, otherRates i)) := by
  have hsumOther : 0 ≤ ∑' i, otherRates i := tsum_nonneg hOther
  have hsum : 0 < rate + ∑' i, otherRates i := by linarith
  have hsection (s : ℝ) (hs : s ∈ Ioi t) :
      (⨅ n, ∏ i ∈ Finset.range n, Real.exp (-otherRates i * s)) =
        Real.exp (-(∑' i, otherRates i) * s) := by
    apply countable_exponential_tail_product otherRates s hOther hOtherSummable
    exact le_trans ht (le_of_lt hs)
  calc
    (∫ s in Ioi t,
        rate * Real.exp (-rate * s) *
          (⨅ n, ∏ i ∈ Finset.range n, Real.exp (-otherRates i * s))) =
      ∫ s in Ioi t,
        rate * Real.exp (-rate * s) *
          Real.exp (-(∑' i, otherRates i) * s) := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro s hs
            change rate * Real.exp (-rate * s) *
              (⨅ n, ∏ i ∈ Finset.range n, Real.exp (-otherRates i * s)) = _
            rw [hsection s hs]
    _ = ∫ s in Ioi t,
        rate * Real.exp (-rate * s) *
          Real.exp (-(∑' i, otherRates i) * s) := rfl
    _ = ∫ s in Ioi t,
        rate * Real.exp (-(rate + ∑' i, otherRates i) * s) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro s hs
          change rate * Real.exp (-rate * s) *
            Real.exp (-(∑' i, otherRates i) * s) = _
          calc
            rate * Real.exp (-rate * s) *
                Real.exp (-(∑' i, otherRates i) * s) =
              rate * (Real.exp (-rate * s) *
                Real.exp (-(∑' i, otherRates i) * s)) := by ring
            _ = rate * Real.exp ((-rate * s) + (-(∑' i, otherRates i) * s)) := by
              rw [← Real.exp_add]
            _ = rate * Real.exp (-(rate + ∑' i, otherRates i) * s) := by
              congr 2
              ring
    _ = rate * ∫ s in Ioi t,
        Real.exp (-(rate + ∑' i, otherRates i) * s) := by
          rw [integral_const_mul]
    _ = rate *
        (Real.exp (-(rate + ∑' i, otherRates i) * t) /
          (rate + ∑' i, otherRates i)) := by
          rw [integral_exp_mul_Ioi (by linarith :
            -(rate + ∑' i, otherRates i) < 0) t]
          rw [neg_div_neg_eq]
    _ = Real.exp (-(rate + ∑' i, otherRates i) * t) *
        (rate / (rate + ∑' i, otherRates i)) := by
          rw [div_eq_mul_inv]
          field_simp [ne_of_gt hsum]

end ProSto.Poisson
