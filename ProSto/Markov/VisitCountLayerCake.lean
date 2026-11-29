import ProSto.Markov.InfiniteVisitsStrongMarkov
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Tail-sum formula for the positive-time visit count

Source: `ch-markov.tex`, the discrete identity `E[N]=Σ_{n≥1}P(N≥n)` used
in the return-count argument. The pathwise identity is proved for the actual
count `pathVisitCountAfterZero`; Tonelli then gives its expectation as the
sum of threshold-event probabilities. Combining with the already established
positive-time marginal/Green-potential identity gives the kernel Green
potential. No geometric-return or Markov recurrence premise is used here.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

/-- The set of strictly positive visit times, indexed from zero. -/
private def afterZeroVisitIndices {E : Type*} [DecidableEq E]
    (y : E) (ω : ℕ → E) : Set ℕ := {n | ω (n + 1) = y}

/-- The `n`th tail event for the positive-time visit count. -/
def pathVisitCountAfterZeroAtLeast {E : Type*} [DecidableEq E]
    (y : E) (n : ℕ) (ω : ℕ → E) : Prop :=
  (n + 1 : ℝ≥0∞) ≤ pathVisitCountAfterZero y ω

private def afterZeroTailIndices {E : Type*} [DecidableEq E]
    (y : E) (ω : ℕ → E) : Set ℕ :=
  {n | pathVisitCountAfterZeroAtLeast y n ω}

/-- Indicator of a positive integer threshold for the visit count. -/
noncomputable def pathVisitCountAfterZeroTailIndicator
    {E : Type*} [DecidableEq E] (y : E) (n : ℕ) (ω : ℕ → E) : ℝ≥0∞ := by
  classical
  exact if pathVisitCountAfterZeroAtLeast y n ω then 1 else 0

/-- Pathwise layer-cake identity: an integer-valued count equals the sum of
the indicators of its positive integer thresholds. -/
theorem pathVisitCountAfterZero_eq_tsum_tailIndicators
    {E : Type*} [DecidableEq E] (y : E) (ω : ℕ → E) :
    pathVisitCountAfterZero y ω =
      ∑' n : ℕ, pathVisitCountAfterZeroTailIndicator y n ω := by
  classical
  let S := afterZeroVisitIndices y ω
  let T := afterZeroTailIndices y ω
  have hcount : pathVisitCountAfterZero y ω = S.encard := by
    unfold pathVisitCountAfterZero
    calc
      (∑' n : ℕ, if ω (n + 1) = y then (1 : ℝ≥0∞) else 0) =
          ∑' n : S, (1 : ℝ≥0∞) := by
            have hif : (fun n : ℕ => if ω (n + 1) = y
                then (1 : ℝ≥0∞) else 0) = S.indicator (fun _ => (1 : ℝ≥0∞)) := by
              funext n
              simp [S, afterZeroVisitIndices, Set.indicator]
            rw [hif]
            symm
            exact tsum_subtype S (fun _ => (1 : ℝ≥0∞))
      _ = S.encard := ENNReal.tsum_set_one S
  have htail : (∑' n : ℕ, pathVisitCountAfterZeroTailIndicator y n ω) = T.encard := by
    calc
      (∑' n : ℕ, pathVisitCountAfterZeroTailIndicator y n ω) =
          ∑' n : T, (1 : ℝ≥0∞) := by
            have hif : (fun n : ℕ => pathVisitCountAfterZeroTailIndicator y n ω) =
                T.indicator (fun _ => (1 : ℝ≥0∞)) := by
              funext n
              simp [T, afterZeroTailIndices, pathVisitCountAfterZeroTailIndicator,
                Set.indicator]
            rw [hif]
            symm
            exact tsum_subtype T (fun _ => (1 : ℝ≥0∞))
      _ = T.encard := ENNReal.tsum_set_one T
  have hST : S.encard = T.encard := by
    by_cases hS : S.Finite
    · have hcard : S.encard = (hS.toFinset.card : ℕ∞) :=
        hS.encard_eq_coe_toFinset_card
      have hT : T = {n | n < hS.toFinset.card} := by
        ext n
        change (n + 1 : ℝ≥0∞) ≤ pathVisitCountAfterZero y ω ↔
          n < hS.toFinset.card
        rw [hcount, hcard]
        norm_cast
      rw [hT]
      rw [hcard]
      have hrange : {n : ℕ | n < hS.toFinset.card} =
          (Finset.range hS.toFinset.card : Set ℕ) := by
        ext n
        simp
      rw [hrange, Set.encard_coe_eq_coe_finsetCard]
      simp
    · have hSinf : S.Infinite := by
        exact (Set.finite_or_infinite S).resolve_left hS
      have hencard : S.encard = ⊤ := hSinf.encard_eq
      have hT : T = Set.univ := by
        ext n
        change (n + 1 : ℝ≥0∞) ≤ pathVisitCountAfterZero y ω ↔ True
        rw [hcount, hencard]
        simp
      rw [hencard, hT, Set.encard_univ]
      simp
  rw [hcount, htail, hST]

/-- Tonelli turns the pathwise tail-indicator identity into the usual
`E[N]=Σₙ P(N≥n+1)` formula for any measure on path space. -/
theorem lintegral_pathVisitCountAfterZero_eq_tsum_tailProbability
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E] (P : Measure (ℕ → E)) (y : E) :
    (∫⁻ ω, pathVisitCountAfterZero y ω ∂P) =
      ∑' n : ℕ, P {ω | pathVisitCountAfterZeroAtLeast y n ω} := by
  classical
  have hCountMeas : Measurable (pathVisitCountAfterZero y) := by
    unfold pathVisitCountAfterZero
    apply Measurable.tsum
    intro k
    exact Measurable.ite
      ((measurableSet_singleton y).preimage
        (measurable_pi_apply (k + 1) : Measurable (fun ω : ℕ → E => ω (k + 1))))
      measurable_const measurable_const
  have hEvent (n : ℕ) : MeasurableSet
      {ω : ℕ → E | pathVisitCountAfterZeroAtLeast y n ω} := by
    exact measurableSet_le measurable_const hCountMeas
  have hterm (n : ℕ) : Measurable (fun ω : ℕ → E =>
      pathVisitCountAfterZeroTailIndicator y n ω) := by
    -- The threshold event is measurable because the visit count is a
    -- countable sum of measurable coordinate indicators.
    unfold pathVisitCountAfterZeroTailIndicator
    exact Measurable.ite (hEvent n) measurable_const measurable_const
  calc
    (∫⁻ ω, pathVisitCountAfterZero y ω ∂P) =
        ∫⁻ ω, ∑' n : ℕ, pathVisitCountAfterZeroTailIndicator y n ω ∂P := by
            apply lintegral_congr_ae
            exact Filter.Eventually.of_forall fun ω =>
              pathVisitCountAfterZero_eq_tsum_tailIndicators y ω
    _ = ∑' n : ℕ, ∫⁻ ω,
        pathVisitCountAfterZeroTailIndicator y n ω ∂P :=
          lintegral_tsum (fun n => (hterm n).aemeasurable)
    _ = ∑' n : ℕ, P {ω | pathVisitCountAfterZeroAtLeast y n ω} := by
          apply tsum_congr
          intro n
          have hEvent' := hEvent n
          have hindicator : (fun ω : ℕ → E =>
              pathVisitCountAfterZeroTailIndicator y n ω) =
              Set.indicator {ω | pathVisitCountAfterZeroAtLeast y n ω}
                (fun _ => (1 : ℝ≥0∞)) := by
            funext ω
            simp [pathVisitCountAfterZeroTailIndicator, Set.indicator]
          rw [hindicator, lintegral_indicator hEvent']
          simp

/-- Consequently the expectation of the positive-time visit count is the
positive-time kernel Green potential, expressed as a sum of threshold
probabilities. -/
theorem kernelGreenPotentialStar_eq_tsum_visitCount_tailProbability
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (hMarginal : ∀ x n y, P x {ω | ω n = y} = countableKernelPower K n x y)
    (x y : E) :
    kernelGreenPotentialStar K x y =
      ∑' n : ℕ, P x {ω | pathVisitCountAfterZeroAtLeast y n ω} := by
  rw [← pathGreenPotentialStar_eq_kernelGreenPotentialStar K P hMarginal x y]
  unfold pathGreenPotentialStar
  rw [← lintegral_pathVisitCountAfterZero_eq_tsum_tailProbability (P x) y]
  congr 1

end ProSto.Markov
