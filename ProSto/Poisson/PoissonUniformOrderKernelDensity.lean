import ProSto.Poisson.PoissonUniformOrderStatisticKernel
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! Finiteness and the actual density kernel required for disintegration. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonUniformOrderDensity_ne_top (n : ℕ) (t : ℝ) (w : Fin n → ℝ) :
    poissonUniformOrderDensity n t w ≠ ∞ := by
  classical
  by_cases hw : w ∈ poissonUniformSimplex n t
  · rw [poissonUniformOrderDensity, Set.indicator_of_mem hw]
    cases n with
    | zero => simp
    | succ n =>
      have ht : 0 < t := lt_trans (hw.2 0 (Set.mem_univ _)).1 (hw.2 0 (Set.mem_univ _)).2
      exact ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr ht)))
  · rw [poissonUniformOrderDensity, Set.indicator_of_notMem hw]
    exact ENNReal.zero_ne_top

instance poissonUniformOrderDensityKernel_sfinite (n : ℕ) :
    IsSFiniteKernel (poissonUniformOrderDensityKernel n) :=
  Kernel.IsSFiniteKernel.withDensity _ (poissonUniformOrderDensity_ne_top n)

theorem poissonUniformOrderDensityKernel_eq_pos (n : ℕ) (t : ℝ) (ht : 0 < t) :
    poissonUniformOrderDensityKernel n t = poissonUniformOrderKernel n t := by
  rw [poissonUniformOrderKernel_apply_pos n t ht, poissonUniformOrderDensityKernel_apply,
    poisson_uniform_order_statistic_density n t ht]

end ProSto.Poisson
