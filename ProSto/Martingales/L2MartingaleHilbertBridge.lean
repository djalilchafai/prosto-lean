import Mathlib.MeasureTheory.Function.L2Space
import ProSto.Martingales.L2MartingaleIncrementOrthogonality
import ProSto.Martingales.L2MartingaleConvergenceAssembly

/-!
# Hilbert-space bridge for the bounded-L² martingale proof

Source: `ch-martingales.tex`, theorem `martborL2`, lines 1624–1639.
This module represents each coordinate by its `Lp ℝ 2 μ` class, turns the
conditional-expectation orthogonality of increments into Hilbert-space
orthogonality, and proves the `Ico` tail-variance identity required by the
convergence assembly theorem.
-/

open MeasureTheory
open scoped BigOperators MeasureTheory ProbabilityTheory

namespace ProSto.Martingales

/-- The L² equivalence class of the martingale at time `n`. -/
noncomputable def martingaleL2Class
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} (M : ℕ → Ω → ℝ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) (n : ℕ) : Lp ℝ 2 μ :=
  (hL2 n).toLp (M n)

/-- The Hilbert inner product of two L² martingale increments is the integral
of their pointwise product. -/
theorem martingaleL2Increment_inner_eq_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hL2 : ∀ n, MemLp (M n) 2 μ) (i j : ℕ) :
    @inner ℝ (Lp ℝ 2 μ) _
      (martingaleL2Class M hL2 (i + 1) - martingaleL2Class M hL2 i)
      (martingaleL2Class M hL2 (j + 1) - martingaleL2Class M hL2 j) =
      ∫ ω, (M (i + 1) ω - M i ω) * (M (j + 1) ω - M j ω) ∂μ := by
  simp only [L2.inner_def, RCLike.inner_apply, conj_trivial]
  refine integral_congr_ae ?_
  filter_upwards
    [Lp.coeFn_sub (martingaleL2Class M hL2 (i + 1)) (martingaleL2Class M hL2 i),
      (hL2 (i + 1)).coeFn_toLp, (hL2 i).coeFn_toLp,
      Lp.coeFn_sub (martingaleL2Class M hL2 (j + 1)) (martingaleL2Class M hL2 j),
      (hL2 (j + 1)).coeFn_toLp, (hL2 j).coeFn_toLp]
    with ω hiSub hi1 hi0 hjSub hj1 hj0
  simp only [martingaleL2Class] at hiSub hi1 hi0 hjSub hj1 hj0 ⊢
  simp only [Pi.sub_apply] at hiSub hjSub
  rw [hiSub, hi1, hi0, hjSub, hj1, hj0]
  ring

/-- In the Hilbert representation, each one-step increment is orthogonal to
every distinct increment. -/
theorem martingaleL2Increments_pairwise_orthogonal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {i j : ℕ} (hij : i ≠ j) :
    @inner ℝ (Lp ℝ 2 μ) _
      (martingaleL2Class M hL2 (i + 1) - martingaleL2Class M hL2 i)
      (martingaleL2Class M hL2 (j + 1) - martingaleL2Class M hL2 j) = 0 := by
  rw [martingaleL2Increment_inner_eq_integral]
  rcases lt_or_gt_of_ne hij with h | h
  · have horth := martingaleIncrement_integral_mul_eq_zero ℱ M hM hL2
      (by omega : 1 ≤ i + 1) (by omega : i + 1 < j + 1)
    simpa [martingaleIncrement] using horth.2
  · have horth := martingaleIncrement_integral_mul_eq_zero ℱ M hM hL2
      (by omega : 1 ≤ j + 1) (by omega : j + 1 < i + 1)
    calc
      ∫ ω, (M (i + 1) ω - M i ω) * (M (j + 1) ω - M j ω) ∂μ =
          ∫ ω, (M (j + 1) ω - M j ω) * (M (i + 1) ω - M i ω) ∂μ := by
            apply integral_congr_ae
            filter_upwards with ω
            ring
      _ = 0 := by simpa [martingaleIncrement] using horth.2

/-- The source's tail-variance identity in the Hilbert space `L²(μ)`, with
the exact finite interval `Ico n (n+m)` used by the convergence assembly. -/
theorem martingaleL2_tailVariance
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) :
    ∀ n m,
      @inner ℝ (Lp ℝ 2 μ) _
        (martingaleL2Class M hL2 (n + m) - martingaleL2Class M hL2 n)
        (martingaleL2Class M hL2 (n + m) - martingaleL2Class M hL2 n) =
        ∑ k ∈ Finset.Ico n (n + m),
          martingaleIncrementEnergy (martingaleL2Class M hL2) k := by
  intro n m
  apply martingaleTail_inner_eq_sum_squared_increments
  intro i hi j hj hij
  exact martingaleL2Increments_pairwise_orthogonal ℱ M hM hL2 hij

end ProSto.Martingales
