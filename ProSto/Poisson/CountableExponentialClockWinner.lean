import ProSto.Poisson.CountableQueueIntersection
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Countable exponential clock winner

Source: the section integral and countable-product passage in the proof of
Lemma `exp-compet`, `ch-poisson.tex`, lines 1853–1867. This module is the
dedicated continuation after the audited queue-indicator lemmas.
-/

open MeasureTheory ProbabilityTheory Filter Set
open Filter

namespace ProSto.Poisson

private theorem exp_partial_product_antitone (rates : ℕ → ℝ) (t : ℝ)
    (hrates : ∀ i, 0 ≤ rates i) (ht : 0 ≤ t) :
    Antitone (fun n => ∏ i ∈ Finset.range n, Real.exp (-rates i * t)) := by
  intro m n hmn
  have hn : n = m + (n - m) := by omega
  rw [hn]
  dsimp
  rw [Finset.prod_range_add]
  apply mul_le_of_le_one_right
  · exact Finset.prod_nonneg fun i hi => (Real.exp_pos _).le
  · apply Finset.prod_le_one₀
    · intro i hi
      exact (Real.exp_pos _).le
    · intro i hi
      rw [Real.exp_le_one_iff]
      nlinarith [hrates (m + i), ht]

/-- The finite products of exponential queue tails converge to the queue tail
at the sum of all rates. This is the numerical infinite-product limit used in
the course's section-integral calculation. -/
theorem countable_exponential_tail_product
    (rates : ℕ → ℝ) (t : ℝ) (hrates : ∀ i, 0 ≤ rates i)
    (hSummable : Summable rates) (ht : 0 ≤ t) :
    (⨅ n, ∏ i ∈ Finset.range n, Real.exp (-rates i * t)) =
      Real.exp (-(∑' i, rates i) * t) := by
  have hPartialSum : Filter.Tendsto
      (fun n => ∑ i ∈ Finset.range n, rates i) atTop (nhds (∑' i, rates i)) :=
    hSummable.hasSum.tendsto_sum_nat
  have hExp : Filter.Tendsto
      (fun n => Real.exp (-(∑ i ∈ Finset.range n, rates i) * t)) atTop
      (nhds (Real.exp (-(∑' i, rates i) * t))) := by
    have hcont : Continuous (fun s : ℝ => Real.exp (-s * t)) := by
      exact Real.continuous_exp.comp ((continuous_neg.comp continuous_id).mul continuous_const)
    have hmap := hcont.continuousAt.tendsto.comp hPartialSum
    convert hmap using 1 <;> congr 1 <;> ring
  have hProdExp (n : ℕ) :
      (∏ i ∈ Finset.range n, Real.exp (-rates i * t)) =
        Real.exp (-(∑ i ∈ Finset.range n, rates i) * t) := by
    rw [← Real.exp_sum]
    congr 1
    calc
      (∑ i ∈ Finset.range n, -rates i * t) =
          (∑ i ∈ Finset.range n, -rates i) * t := by rw [Finset.sum_mul]
      _ = (-(∑ i ∈ Finset.range n, rates i)) * t := by
          rw [Finset.sum_neg_distrib]
  have hAnti := exp_partial_product_antitone rates t hrates ht
  have hProdTendsto : Filter.Tendsto
      (fun n => ∏ i ∈ Finset.range n, Real.exp (-rates i * t)) atTop
      (nhds (Real.exp (-(∑' i, rates i) * t))) := by
    convert hExp using 1
    funext n
    exact hProdExp n
  have hInfTendsto : Filter.Tendsto
      (fun n => ∏ i ∈ Finset.range n, Real.exp (-rates i * t)) atTop
      (nhds (⨅ n, ∏ i ∈ Finset.range n, Real.exp (-rates i * t))) := by
    apply tendsto_atTop_ciInf hAnti
    refine ⟨0, ?_⟩
    rintro x ⟨n, rfl⟩
    exact Finset.prod_nonneg fun i hi => (Real.exp_pos _).le
  exact tendsto_nhds_unique hInfTendsto hProdTendsto

end ProSto.Poisson
