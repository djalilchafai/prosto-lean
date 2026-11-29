import ProSto.Poisson.ExponentialClockProductDivergence

/-!
# Finite-product upper bound for the zero–one clock lemma

Source: the footnote in the proof of `exp-loi-0-1` in `ch-poisson.tex`,
lines 313–316. The complementary finite estimate to
`ExponentialClockProductDivergence.lean` is
`∏ (1 + aᵢ) ≤ exp (∑ aᵢ)`. We prove it by taking logarithms termwise and using
`log (1 + a) ≤ a` for nonnegative `a`. This is the finite bound behind the
convergent-series direction; it does not prove convergence of the infinite
product or the stated product-series equivalence.
-/

namespace ProSto.Poisson

/-- For nonnegative terms, a finite product of `1 + aᵢ` is bounded above by
the exponential of their sum. The proof follows the logarithmic estimate
used in the convergent direction of the `exp-loi-0-1` footnote. -/
theorem finite_product_one_add_le_exp_sum
    {ι : Type*} [DecidableEq ι] (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (s : Finset ι) :
    (∏ i ∈ s, (1 + a i)) ≤ Real.exp (∑ i ∈ s, a i) := by
  have hproduct :
      (∏ i ∈ s, (1 + a i)) =
        Real.exp (∑ i ∈ s, Real.log (1 + a i)) := by
    calc
      (∏ i ∈ s, (1 + a i)) =
          ∏ i ∈ s, Real.exp (Real.log (1 + a i)) := by
            apply Finset.prod_congr rfl
            intro i hi
            rw [Real.exp_log (by linarith [ha i])]
      _ = Real.exp (∑ i ∈ s, Real.log (1 + a i)) := by
            rw [← Real.exp_sum]
  have hlogsum :
      (∑ i ∈ s, Real.log (1 + a i)) ≤ ∑ i ∈ s, a i := by
    apply Finset.sum_le_sum
    intro i hi
    have hpos : 0 < 1 + a i := by linarith [ha i]
    have hlog := Real.log_le_sub_one_of_pos hpos
    linarith
  rw [hproduct]
  exact Real.exp_le_exp.mpr hlogsum

end ProSto.Poisson
