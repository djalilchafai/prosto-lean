import Mathlib
import ProSto.Poisson.ExponentialClockProductConvergenceBound

open Filter
open scoped Topology

/-!
# Partial sums and products in the exponential-clock footnote

Source: the footnote to `exp-loi-0-1` in `ch-poisson.tex`, lines 313–316.
For nonnegative terms, the two finite estimates proved in
`ExponentialClockProductDivergence` and `ExponentialClockProductConvergenceBound`
give the comparison of the partial sums and partial products. This file turns
those finite estimates into equivalence of convergence of the two sequences.
Lean indexes `a` from zero: `a i` represents the course's term `a_{i+1}`
indexed from one, so `range n` contains exactly the first `n` course terms.
It does not invoke a theorem comparing an infinite series and product.
-/

namespace ProSto.Poisson

/-- The partial sum through indices strictly below `n`. -/
def clockPartialSum (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, a i

/-- The partial product through indices strictly below `n`. -/
def clockPartialProduct (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 + a i)

/-- The finite lower and upper estimates, at every partial-sum index. -/
theorem clockPartialBounds (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (n : ℕ) :
    1 + clockPartialSum a n ≤ clockPartialProduct a n ∧
      clockPartialProduct a n ≤ Real.exp (clockPartialSum a n) := by
  constructor
  · simpa [clockPartialSum, clockPartialProduct] using
      one_add_sum_le_prod_one_add a ha (Finset.range n)
  · simpa [clockPartialSum, clockPartialProduct] using
      finite_product_one_add_le_exp_sum a ha (Finset.range n)

private theorem clockPartialSum_monotone (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) : Monotone (clockPartialSum a) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [clockPartialSum, Finset.sum_range_succ]
  linarith [ha n]

private theorem clockPartialProduct_monotone (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) : Monotone (clockPartialProduct a) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [clockPartialProduct, Finset.prod_range_succ]
  have hprod : 0 ≤ ∏ i ∈ Finset.range n, (1 + a i) := by
    exact Finset.prod_nonneg fun i hi => by linarith [ha i]
  have hfactor : 1 ≤ 1 + a n := by linarith [ha n]
  nlinarith [mul_le_mul_of_nonneg_left hfactor hprod]

/-- For nonnegative terms, the partial products converge to a finite real
limit exactly when the partial sums do. The proof uses only the finite
product/sum estimates and monotone convergence of each real sequence. -/
theorem clockPartialProduct_converges_iff_sum
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    (∃ l : ℝ, Filter.Tendsto (clockPartialProduct a) atTop (𝓝 l)) ↔
      ∃ l : ℝ, Filter.Tendsto (clockPartialSum a) atTop (𝓝 l) := by
  have hsumMono := clockPartialSum_monotone a ha
  have hprodMono := clockPartialProduct_monotone a ha
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨U, hU⟩ := hl.bddAbove_range
    have hsumBound : BddAbove (Set.range (clockPartialSum a)) := by
      refine ⟨U, ?_⟩
      rintro x ⟨n, rfl⟩
      have hb := (clockPartialBounds a ha n).1
      have hp := hU ⟨n, rfl⟩
      linarith
    refine ⟨⨆ n, clockPartialSum a n, ?_⟩
    exact tendsto_atTop_ciSup hsumMono hsumBound
  · rintro ⟨l, hl⟩
    obtain ⟨U, hU⟩ := hl.bddAbove_range
    have hprodBound : BddAbove (Set.range (clockPartialProduct a)) := by
      refine ⟨Real.exp U, ?_⟩
      rintro x ⟨n, rfl⟩
      have hs := hU ⟨n, rfl⟩
      calc
        clockPartialProduct a n ≤ Real.exp (clockPartialSum a n) :=
          (clockPartialBounds a ha n).2
        _ ≤ Real.exp U := Real.exp_le_exp.mpr hs
    refine ⟨⨆ n, clockPartialProduct a n, ?_⟩
    exact tendsto_atTop_ciSup hprodMono hprodBound

/-- The partial product tends to infinity exactly when the partial sum does.
This is obtained from the two finite estimates and the monotone-sequence
alternative, rather than from an infinite-product comparison theorem. -/
theorem clockPartialProduct_tendsto_atTop_iff_sum
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    Filter.Tendsto (clockPartialProduct a) atTop atTop ↔
      Filter.Tendsto (clockPartialSum a) atTop atTop := by
  have hsumMono := clockPartialSum_monotone a ha
  constructor
  · intro hprod
    rcases tendsto_atTop_of_monotone hsumMono with hsum | ⟨l, hsum⟩
    · exact hsum
    · obtain ⟨p, hprodFinite⟩ :=
        (clockPartialProduct_converges_iff_sum a ha).2 ⟨l, hsum⟩
      exact False.elim (not_tendsto_nhds_of_tendsto_atTop hprod _ hprodFinite)
  · intro hsum
    have hdom : ∀ n, clockPartialSum a n ≤ clockPartialProduct a n := by
      intro n
      have hb := (clockPartialBounds a ha n).1
      linarith
    exact Filter.tendsto_atTop_mono (l := atTop)
      (f := clockPartialSum a) (g := clockPartialProduct a) hdom hsum

end ProSto.Poisson
