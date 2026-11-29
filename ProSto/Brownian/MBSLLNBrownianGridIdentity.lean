import ProSto.Brownian.MBSLLNGridMartingale

/-!
# Telescoping Brownian grid sums

Source: `ch-brownien.tex`, proof of `MBSLLN`, lines 866–870. This is the
pathwise identification needed to apply the finite-grid Doob estimate to
Brownian values: the sum of consecutive grid increments is the terminal grid
value minus the initial one.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- The discrete sum of successive values on a time grid telescopes to the
terminal value minus the initial value. -/
theorem brownian_grid_partial_sum_eq_terminal_sub_initial
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (t : ℕ → ℝ≥0) (n : ℕ) :
    centeredIncrementPartialSum
      (fun k ω => B (t (k + 1)) ω - B (t k) ω) n =
      fun ω => B (t (n + 1)) ω - B (t 0) ω := by
  funext ω
  simp only [centeredIncrementPartialSum, Finset.sum_apply]
  exact Finset.sum_range_sub (fun k => B (t k) ω) (n + 1)

end ProSto.Brownian
