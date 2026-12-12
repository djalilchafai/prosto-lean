import ProSto.Poisson.NonExplosionInfiniteLaplaceCriterionAssembly

/-!
# Measurability of the source-selected clocks on the infinite product

Source: `ch-poisson.tex:1430–1447`. The waiting time at step `k` is obtained
by evaluating the independent clock array at the pair consisting of the
current embedded state and its occurrence rank. This module proves that this
selection, and hence its nonnegative extended holding time, is measurable on
the infinite path × clock product. It does not yet prove the finite-prefix
Laplace identity `hFinitePrefix`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Poisson

private theorem measurable_clock_evaluation
    {I : Type*} [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I] :
    Measurable (fun q : I × (I → ℝ) => q.2 q.1) := by
  classical
  intro s hs
  have hrepr : {q : I × (I → ℝ) | q.2 q.1 ∈ (s : Set ℝ)} =
      ⋃ i : I, {q : I × (I → ℝ) | q.1 = i} ∩
        {q : I × (I → ℝ) | q.2 i ∈ (s : Set ℝ)} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨q.1, rfl, by simpa using h⟩
    · rintro ⟨i, hi, h⟩
      subst i
      exact h
  change MeasurableSet {q : I × (I → ℝ) | q.2 q.1 ∈ (s : Set ℝ)}
  rw [hrepr]
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.inter
  · exact (measurableSet_singleton i).preimage measurable_fst
  · exact hs.preimage (measurable_pi_apply i |>.comp measurable_snd)

private theorem measurable_infinite_clock_coordinate
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable S] (k : ℕ) :
    Measurable (fun z : ℕ → S => nonExplosionInfiniteClockCoordinate z k) := by
  classical
  let rank : (ℕ → S) → ℕ := fun z =>
    ((Finset.range (k + 1)).filter fun j => z j = z k).card
  have hEq (j : ℕ) : MeasurableSet {z : ℕ → S | z j = z k} := by
    exact measurableSet_diagonal.preimage
      ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
  have hIndicator (j : ℕ) : Measurable (fun z : ℕ → S =>
      if z j = z k then (1 : ℕ) else 0) := by
    exact Measurable.ite (hEq j) measurable_const measurable_const
  have hRank : Measurable rank := by
    have hsum : rank = fun z => ∑ j ∈ Finset.range (k + 1),
        if z j = z k then 1 else 0 := by
      funext z
      change ((Finset.range (k + 1)).filter (fun j => z j = z k)).card = _
      rw [Finset.card_filter]
    rw [hsum]
    exact Finset.measurable_sum (Finset.range (k + 1))
      (fun j hj => hIndicator j)
  have hstate : Measurable (fun z : ℕ → S => z k) := measurable_pi_apply k
  have hpair : Measurable (fun z : ℕ → S => (z k, rank z)) :=
    hstate.prodMk hRank
  simpa [rank, nonExplosionInfiniteClockCoordinate,
    nonExplosionInfiniteOccurrenceRank] using hpair

/-- The occurrence-ranked clock selected by the infinite source construction
is a measurable real-valued random variable on path × clock space. -/
theorem measurable_nonExplosionInfiniteClockWait
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable S] (k : ℕ) :
    Measurable (fun ω : nonExplosionInfiniteClockSpace S =>
      nonExplosionInfiniteClockWait ω k) := by
  let coord : (ℕ → S) → S × ℕ :=
    fun z => nonExplosionInfiniteClockCoordinate z k
  have hcoord : Measurable coord := by
    exact measurable_infinite_clock_coordinate k
  have hpair : Measurable (fun ω : nonExplosionInfiniteClockSpace S =>
      (coord ω.1, ω.2)) := hcoord.comp measurable_fst |>.prodMk measurable_snd
  exact measurable_clock_evaluation.comp hpair

/-- The source holding time is measurable as an extended nonnegative random
variable, since it is the `ofReal` image of the selected exponential clock. -/
theorem measurable_nonExplosionInfiniteClockHolding
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable S] (k : ℕ) :
    Measurable (fun ω : nonExplosionInfiniteClockSpace S =>
      nonExplosionInfiniteClockHolding ω k) := by
  exact ENNReal.measurable_ofReal.comp
    (measurable_nonExplosionInfiniteClockWait k)

/-- Consequently the assembly's uniform holding-time measurability interface
is discharged by the actual source-selected clocks. -/
theorem nonExplosionInfiniteClockHolding_measurable_all
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable S] :
    ∀ k, Measurable (fun ω : nonExplosionInfiniteClockSpace S =>
      nonExplosionInfiniteClockHolding ω k) :=
  measurable_nonExplosionInfiniteClockHolding

end ProSto.Poisson
