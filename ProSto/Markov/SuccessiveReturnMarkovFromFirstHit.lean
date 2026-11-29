import ProSto.Markov.InfiniteReturnsRecurrence

/-!
# Iterating the strong Markov property at successive returns

Source: `ch-markov.tex`, lines 810–812 and 824–827. This module derives the
recursion for the successive-return stages from `StrongMarkovAtFirstHit` by
restarting the path at its first positive return. The pathwise step identifies
`n+1` positive visits with a first return followed by `n` positive visits on
the shifted path. Thus no iterated-return recursion is assumed separately.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

private theorem visitCountAfterZero_measurable
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E] (x : E) :
    Measurable (pathVisitCountAfterZero x) := by
  unfold pathVisitCountAfterZero
  apply Measurable.tsum
  intro n
  exact Measurable.ite
    ((measurableSet_singleton x).preimage
      (measurable_pi_apply (n + 1) : Measurable (fun ω : ℕ → E => ω (n + 1))))
    measurable_const measurable_const

private theorem successiveReturnStage_measurable_local
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E] (x : E) (n : ℕ) :
    MeasurableSet (successiveReturnStage x n) :=
  measurableSet_le measurable_const (visitCountAfterZero_measurable x)

private theorem successiveReturnStage_iff_firstHit_shift
    {E : Type*} [DecidableEq E]
    (T : (ℕ → E) → Option ℕ) (x : E)
    (hFirst : ∀ ω, IsFirstHitTime x T ω)
    (n : ℕ) (ω : ℕ → E) :
    ω ∈ successiveReturnStage x (n + 1) ↔
      (T ω).isSome ∧ pathShiftAtFirstHit T ω ∈ successiveReturnStage x n := by
  classical
  change (((n + 1 : ℕ) : ℝ≥0∞) ≤ pathVisitCountAfterZero x ω) ↔
    ((T ω).isSome = true) ∧
      (n : ℝ≥0∞) ≤ pathVisitCountAfterZero x (pathShiftAtFirstHit T ω)
  rw [Nat.cast_succ]
  cases hT : T ω with
  | none =>
      have hCount := pathVisitCountAfterZero_eq_masked_shift T x hFirst ω
      rw [hT] at hCount
      simp at hCount
      simp [hCount]
  | some t =>
      have hret := hFirst ω
      simp only [IsFirstHitTime, hT] at hret
      have hCount := pathVisitCountAfterZero_eq_masked_shift T x hFirst ω
      rw [hT] at hCount
      simp at hCount
      have hzero : pathShiftAtFirstHit T ω 0 = x := by
        simp [pathShiftAtFirstHit, hT, hret.2.1]
      have hsplit := pathVisitCount_eq_timeZero_add_afterZero x
        (pathShiftAtFirstHit T ω)
      rw [hzero] at hsplit
      simp only [ite_true] at hsplit
      rw [hCount, hsplit]
      have hcancel (a : ℝ≥0∞) :
          ((n + 1 : ℕ) : ℝ≥0∞) ≤ 1 + a ↔ (n : ℝ≥0∞) ≤ a := by
        rw [Nat.cast_succ, add_comm (n : ℝ≥0∞) 1,
          ENNReal.add_le_add_iff_left ENNReal.one_ne_top]
      simpa [Nat.cast_succ] using hcancel
        (pathVisitCountAfterZero x (pathShiftAtFirstHit T ω))

/-- The first-hit strong Markov identity yields the exact stage recursion used
for the geometric return tails. -/
theorem successiveReturnStage_step_of_strongMarkovAtFirstHit
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E]
    (P : E → Measure (ℕ → E))
    (T : E → (ℕ → E) → Option ℕ)
    (hFirst : IsFirstHitFamily T)
    (hStrong : StrongMarkovAtFirstHit P T)
    (x : E) (n : ℕ) :
    P x (successiveReturnStage x (n + 1)) =
      returnProbability P T x x * P x (successiveReturnStage x n) := by
  classical
  let f : (ℕ → E) → ℝ≥0∞ := fun ω =>
    if ω ∈ successiveReturnStage x n then 1 else 0
  have hfMeas : Measurable f :=
    Measurable.ite (successiveReturnStage_measurable_local x n)
      measurable_const measurable_const
  have hf : AEMeasurable f (P x) := hfMeas.aemeasurable
  have hIndicator : (fun ω : ℕ → E =>
      if (T x ω).isSome then f (pathShiftAtFirstHit (T x) ω) else 0) =
      Set.indicator (successiveReturnStage x (n + 1)) (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    have hiff := successiveReturnStage_iff_firstHit_shift (T x) x
      (fun ω => hFirst x ω) n ω
    by_cases hstage : ω ∈ successiveReturnStage x (n + 1)
    · have hhit := hiff.mp hstage
      simp [f, Set.indicator, hstage, hhit]
    · have hhit : ¬ ((T x ω).isSome ∧
          pathShiftAtFirstHit (T x) ω ∈ successiveReturnStage x n) := by
        simpa [hiff] using hstage
      by_cases hsome : (T x ω).isSome = true
      · have hnot : pathShiftAtFirstHit (T x) ω ∉
            successiveReturnStage x n := fun hs => hhit ⟨hsome, hs⟩
        simp [f, Set.indicator, hstage, hsome, hnot]
      · simp [f, Set.indicator, hstage, hsome]
  have hStrong' := hStrong x x f hf
  have hLeft :
      (∫⁻ ω, if (T x ω).isSome then
          f (pathShiftAtFirstHit (T x) ω) else 0 ∂P x) =
        P x (successiveReturnStage x (n + 1)) := by
    rw [hIndicator, lintegral_indicator (successiveReturnStage_measurable_local x (n + 1))]
    simp
  have hRight : (∫⁻ ω, f ω ∂P x) =
      P x (successiveReturnStage x n) := by
    have hfIndicator : f = Set.indicator (successiveReturnStage x n)
        (fun _ => (1 : ℝ≥0∞)) := by
      funext ω
      simp [f, Set.indicator]
    rw [hfIndicator, lintegral_indicator (successiveReturnStage_measurable_local x n)]
    simp
  have hHit : P x {ω | (T x ω).isSome} = returnProbability P T x x := by
    rw [firstHitIsSome_eq_firstHitAtYEvent (T x) x (hFirst x)]
    rfl
  rw [hLeft, hRight, hHit] at hStrong'
  exact hStrong'

/-- The successive-return contract used by the geometric-tail proof is now
derived solely from first-hit strong Markov and the pathwise first-hit laws. -/
theorem successiveReturnMarkovContract_of_strongMarkovAtFirstHit
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E]
    (P : E → Measure (ℕ → E))
    (T : E → (ℕ → E) → Option ℕ)
    (hFirst : IsFirstHitFamily T)
    (hStrong : StrongMarkovAtFirstHit P T) (x : E) :
    SuccessiveReturnMarkovContract P T x := by
  refine ⟨hFirst, ?_⟩
  intro n
  exact successiveReturnStage_step_of_strongMarkovAtFirstHit
    P T hFirst hStrong x n

/-- Source-facing recurrence implication: when the first-return probability is
one, first-hit strong Markov iterated at the successive returns gives
infinitely many positive-time visits almost surely, and hence an infinite
diagonal positive-time Green potential. -/
theorem kernelGreenPotentialStar_eq_top_of_selfReturnProbability_eq_one_of_strongMarkovAtFirstHit
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E] [Countable E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (hMarginal : ∀ x n y,
      P x {ω | ω n = y} = countableKernelPower K n x y)
    (x : E) (hProb : IsProbabilityMeasure (P x))
    (T : E → (ℕ → E) → Option ℕ)
    (hFirst : IsFirstHitFamily T)
    (hStrong : StrongMarkovAtFirstHit P T)
    (hρ : returnProbability P T x x = 1) :
    kernelGreenPotentialStar K x x = ⊤ := by
  let hReturn := successiveReturnMarkovContract_of_strongMarkovAtFirstHit
    P T hFirst hStrong x
  exact kernelGreenPotentialStar_eq_top_of_selfReturnProbability_eq_one
    K P hMarginal x hProb T hReturn hρ

end ProSto.Markov
