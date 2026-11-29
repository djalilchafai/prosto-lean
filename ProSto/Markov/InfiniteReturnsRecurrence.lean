import ProSto.Markov.InfiniteVisitsStrongMarkov

/-!
# Successive returns at a recurrent state

Source: `ch-markov.tex`, lines 810–812. The course invokes the Markov property
at successive return times. `StrongMarkovAtFirstHit` in
`GreenPotentialFirstHit` only covers one first hit, so this file exposes the
missing iterated-return contract explicitly. Under that contract, the proof
iterates the one-excursion probability and takes the countable intersection;
the infinite-visit event is then identified with the positive-time occupation
potential by Tonelli.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

/-- The source property needed to iterate the Markov argument over successive
returns. `stage n` means that at least `n` strictly positive returns have
occurred. `step` is the strong Markov calculation at the `n`th return; it is
kept as an explicit contract because the current path-law interface only
formalizes strong Markov at the first hit. -/
def successiveReturnStage {E : Type*} [DecidableEq E]
    (x : E) (n : ℕ) : Set (ℕ → E) :=
  {ω | (n : ℝ≥0∞) ≤ pathVisitCountAfterZero x ω}

private theorem pathVisitCountAfterZero_measurable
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

private theorem successiveReturnStage_measurable
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E] (x : E) (n : ℕ) :
    MeasurableSet (successiveReturnStage x n) := by
  exact measurableSet_le measurable_const (pathVisitCountAfterZero_measurable x)

/-- On every path, infinitely many visits and an infinite positive-time visit
count are equivalent. -/
theorem pathInfiniteVisits_iff_afterZero_count_eq_top
    {E : Type*} [DecidableEq E] (x : E) (ω : ℕ → E) :
    pathVisitCount x ω = ⊤ ↔ pathVisitCountAfterZero x ω = ⊤ := by
  rw [pathVisitCount_eq_timeZero_add_afterZero]
  simp only [ENNReal.add_eq_top]
  have hzero : (if ω 0 = x then (1 : ℝ≥0∞) else 0) ≠ ⊤ := by
    by_cases h : ω 0 = x <;> simp [h]
  simp [hzero]

private theorem successiveReturnStages_inter_eq_infiniteVisits
    {E : Type*} [DecidableEq E] (x : E) :
    (⋂ n, successiveReturnStage x n) = pathInfiniteVisitsSet x := by
  ext ω
  simp only [Set.mem_iInter, successiveReturnStage, Set.mem_ofPred_eq,
    pathInfiniteVisitsSet]
  change (∀ n : ℕ, (n : ℝ≥0∞) ≤ pathVisitCountAfterZero x ω) ↔
    pathVisitCount x ω = ⊤
  rw [pathInfiniteVisits_iff_afterZero_count_eq_top]
  constructor
  · intro h
    by_contra hne
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
    exact (not_lt_of_ge (h n)) hn
  · intro h n
    simp [h]

/-- The only probabilistic gap needed to iterate recurrence: at the nth return,
the strong Markov property gives the one-excursion factor `ρ` for the next
strictly positive return. Stages themselves are defined as at least n positive
visits, and their intersection is proved pathwise below. -/
structure SuccessiveReturnMarkovContract
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E]
    (P : E → Measure (ℕ → E)) (T : E → (ℕ → E) → Option ℕ)
    (x : E) where
  firstHit : IsFirstHitFamily T
  step : ∀ n, P x (successiveReturnStage x (n + 1)) =
    returnProbability P T x x * P x (successiveReturnStage x n)

/-- If each return excursion has probability one of producing the next return,
then every finite stage and their countable intersection have probability one.
This is the repeated-first-return step stated on its exact required interface. -/
theorem probability_infiniteReturns_eq_one_of_rho_eq_one
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E]
    (P : E → Measure (ℕ → E)) (T : E → (ℕ → E) → Option ℕ) (x : E)
    (hProb : IsProbabilityMeasure (P x))
    (hReturn : SuccessiveReturnMarkovContract P T x)
    (hρ : returnProbability P T x x = 1) :
    P x (pathInfiniteVisitsSet x) = 1 := by
  have hStage : ∀ n, P x (successiveReturnStage x n) = 1 := by
    intro n
    induction n with
    | zero =>
        have hzero : successiveReturnStage x 0 = Set.univ := by
          ext ω
          simp [successiveReturnStage]
        rw [hzero]
        exact hProb.measure_univ
    | succ n ih =>
        calc
          P x (successiveReturnStage x (n + 1)) =
              returnProbability P T x x * P x (successiveReturnStage x n) := hReturn.step n
          _ = returnProbability P T x x * 1 := by rw [ih]
          _ = 1 := by rw [hρ]; simp
  have hStageFinite (n : ℕ) : P x (successiveReturnStage x n) ≠ ⊤ := by
    rw [hStage n]
    simp
  have hNull : P x (⋃ n, (successiveReturnStage x n)ᶜ) = 0 :=
    measure_iUnion_null fun n => by
      rw [measure_compl (successiveReturnStage_measurable x n) (hStageFinite n),
        hProb.measure_univ, hStage n]
      simp
  have hInterMeas : MeasurableSet (⋂ n, successiveReturnStage x n) :=
    MeasurableSet.iInter (successiveReturnStage_measurable x)
  have hComplementNull : P x ((⋂ n, successiveReturnStage x n)ᶜ) = 0 := by
    rw [Set.compl_iInter]
    exact hNull
  have hInterOne : P x (⋂ n, successiveReturnStage x n) = 1 := by
    have hsum := measure_add_measure_compl (μ := P x) hInterMeas
    rw [hComplementNull, hProb.measure_univ] at hsum
    simpa using hsum
  rw [← successiveReturnStages_inter_eq_infiniteVisits]
  exact hInterOne

/-- Recurrence forces the diagonal positive-time Green potential to be infinite,
provided the successive-return contract supplied by the strong Markov property
is available. This completes the source chain from infinitely many returns to
the expected occupation count via the path-potential/Tonelli identity. -/
theorem kernelGreenPotentialStar_eq_top_of_selfReturnProbability_eq_one
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (hMarginal : ∀ x n y, P x {ω | ω n = y} = countableKernelPower K n x y)
    (x : E) (hProb : IsProbabilityMeasure (P x))
    (T : E → (ℕ → E) → Option ℕ)
    (hReturn : SuccessiveReturnMarkovContract P T x)
    (hρ : returnProbability P T x x = 1) :
    kernelGreenPotentialStar K x x = ⊤ := by
  have hInfinite := probability_infiniteReturns_eq_one_of_rho_eq_one P T x
    hProb hReturn hρ
  have hAE : ∀ᵐ ω ∂P x,
      (∑' n : ℕ, if ω (n + 1) = x then (1 : ℝ≥0∞) else 0) = ⊤ := by
    rw [ae_iff]
    have hbad : P x {ω | ¬
        (∑' n : ℕ, if ω (n + 1) = x then (1 : ℝ≥0∞) else 0) = ⊤} = 0 := by
      have hInfSet : pathInfiniteVisitsSet x =
          {ω | (∑' n : ℕ, if ω (n + 1) = x then (1 : ℝ≥0∞) else 0) = ⊤} := by
        ext ω
        change pathVisitCount x ω = ⊤ ↔
          pathVisitCountAfterZero x ω = ⊤
        exact pathInfiniteVisits_iff_afterZero_count_eq_top x ω
      have hBadEq : {ω | ¬
          (∑' n : ℕ, if ω (n + 1) = x then (1 : ℝ≥0∞) else 0) = ⊤} =
          (pathInfiniteVisitsSet x)ᶜ := by
        ext ω
        change (¬ pathVisitCountAfterZero x ω = ⊤) ↔
          ¬ pathVisitCount x ω = ⊤
        rw [← pathInfiniteVisits_iff_afterZero_count_eq_top]
      rw [hBadEq, measure_compl (pathInfiniteVisitsSet_measurable x)
        (by rw [hInfinite]; simp)]
      rw [hProb.measure_univ, hInfinite]
      simp
    exact hbad
  have hIntegral : pathGreenPotentialStar (P x) x = ⊤ := by
    unfold pathGreenPotentialStar
    rw [lintegral_congr_ae hAE, lintegral_const, hProb.measure_univ]
    simp
  rw [← pathGreenPotentialStar_eq_kernelGreenPotentialStar K P hMarginal x x]
  exact hIntegral

end ProSto.Markov
