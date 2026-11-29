import ProSto.Poisson.CountableIndependentProductExpectation
import Mathlib.Probability.HasLaw

/-!
# Countably many exponential clock tails

Source: the section integral in the proof of Lemma `exp-compet`,
`ch-poisson.tex`, lines 1853–1867. This module applies the course's
independent bounded-product limit to queue indicators `1_{V_i > t}`. The
established result equates the integral of their pointwise decreasing product
with the infimum of finite products of real tail measures. It does not yet
identify the integrand with the indicator of the countable intersection or
address the winning index.
-/

open MeasureTheory ProbabilityTheory Set

namespace ProSto.Poisson

/-- The integral of the pointwise decreasing product of queue indicators is
the infimum of the finite products of their real tail measures. -/
theorem integral_countable_queue_products_eq_iInf_tail_products
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : ℕ → Ω → ℝ) (hV : ∀ i, Measurable (V i))
    (hIndep : iIndepFun V μ) (t : ℝ) :
    ∫ ω, (⨅ n, independentProductPartial
        (fun i ω => (Ioi t).indicator (fun _ => (1 : ℝ)) (V i ω)) n ω) ∂μ =
      ⨅ n, ∏ i ∈ Finset.range n, μ.real {ω | t < V i ω} := by
  classical
  let q : ℝ → ℝ := (Ioi t).indicator (fun _ => (1 : ℝ))
  let Y : ℕ → Ω → ℝ := fun i ω => q (V i ω)
  have hq : Measurable q := measurable_one.indicator measurableSet_Ioi
  have hYmeas (i : ℕ) : Measurable (Y i) := by
    exact hq.comp (hV i)
  have hYindep : iIndepFun Y μ := by
    change iIndepFun (fun i ω => q (V i ω)) μ
    exact hIndep.comp (fun _ => q) (fun _ => hq)
  have hYstrong (i : ℕ) : AEStronglyMeasurable (Y i) μ :=
    (hYmeas i).aestronglyMeasurable
  have hYnonneg (i : ℕ) : 0 ≤ᵐ[μ] Y i := by
    filter_upwards with ω
    simp only [Y, q, Set.indicator_apply]
    split_ifs <;> norm_num
  have hYleone (i : ℕ) : Y i ≤ᵐ[μ] 1 := by
    filter_upwards with ω
    simp only [Y, q, Set.indicator_apply]
    split_ifs <;> norm_num
  have hprod := independent_bounded_product_expectation μ Y hYstrong hYmeas
    hYindep hYnonneg hYleone
  have hmeans (i : ℕ) : ∫ ω, Y i ω ∂μ = μ.real {ω | t < V i ω} := by
    have hfun : Y i = (V i ⁻¹' Ioi t).indicator (fun _ => (1 : ℝ)) := by
      funext ω
      simp [Y, q, Set.indicator_apply]
    rw [hfun]
    change ∫ ω, (V i ⁻¹' Ioi t).indicator (1 : Ω → ℝ) ω ∂μ = _
    rw [integral_indicator_one ((hV i) measurableSet_Ioi)]
    congr 1
  rw [hprod]
  apply iInf_congr
  intro n
  apply Finset.prod_congr rfl
  intro i hi
  exact hmeans i

end ProSto.Poisson
