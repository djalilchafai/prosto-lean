import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The uniform probability mass function on a finite set

Mathlib removed `PMF.uniformOfFinset` (2026-10) in favour of the measure
`MeasureTheory.Measure.uniformOfFinset`. Several course statements describe a
Markov transition row, i.e. a `PMF`, chosen uniformly in a finite set (graph
neighbours, lattice steps, PageRank links, Cayley-graph generators). This module
provides that `PMF` once, under the course namespace, with the same formula as
the former Mathlib definition, and links it to Mathlib's uniform measure
(`toMeasure_uniformPMF`).
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto

/-- The uniform law on a nonempty finset `s`, as a probability mass function:
each point of `s` has mass `1 / #s`. -/
noncomputable def uniformPMF {α : Type*} (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  exact PMF.ofFinset (fun a => if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by
      rw [Finset.sum_ite_of_true (fun _ h => h), Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simpa using hs.ne_empty) (by simp))
    (fun a ha => by simp [ha])

theorem uniformPMF_apply {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (a : α) : uniformPMF s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  unfold uniformPMF
  simp only [PMF.ofFinset_apply]
  split_ifs <;> simp_all

@[simp] theorem uniformPMF_support {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    (uniformPMF s hs).support = (s : Set α) := by
  classical
  ext a
  rw [PMF.mem_support_iff, uniformPMF_apply]
  by_cases ha : a ∈ s <;> simp [ha]

/-- The measure of `uniformPMF s hs` is Mathlib's uniform measure on `s`. -/
theorem toMeasure_uniformPMF {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Finset α) (hs : s.Nonempty) :
    (uniformPMF s hs).toMeasure = Measure.uniformOfFinset s := by
  classical
  ext t ht
  rw [PMF.toMeasure_apply _ ht, Measure.uniformOfFinset_apply,
    tsum_eq_sum (s := s) (fun x hx => by simp [Set.indicator, uniformPMF_apply, hx]),
    div_eq_mul_inv, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases hxt : x ∈ t <;> simp [Set.indicator, uniformPMF_apply, hx, hxt]

end ProSto
