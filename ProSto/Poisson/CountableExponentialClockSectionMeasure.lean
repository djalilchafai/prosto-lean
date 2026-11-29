import Mathlib.Probability.Independence.InfinitePi
import ProSto.Poisson.ExponentialFiniteExpectation

/-!
# Measure-theoretic section for a countable exponential-clock winner

Source: the first equality in the countable section calculation for
`exp-compet`, `ch-poisson.tex`, lines 1853–1867. The clocks are split into a
distinguished clock and the countable sequence of all other clocks. Mutual
independence of the latter is represented by their infinite product law;
independence of that sequence from the distinguished clock is stated
explicitly. The theorem identifies the probability with its section integral.
The separate numerical evaluation of that integral is in
`CountableExponentialClockSectionIntegral`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

/-- Integrating sections of the product-law event gives the probability that
the distinguished clock is at least `t` and every other clock is strictly
larger. The infinite product measure makes the mutual independence of the
other clocks explicit; `hIndep` states their independence from the
distinguished clock. -/
theorem countable_clock_winner_event_eq_section_lintegral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rate : ℝ) (otherRates : ℕ → ℝ)
    (hOtherRates : ∀ j, 0 < otherRates j)
    (U : Ω → ℝ) (W : Ω → ℕ → ℝ)
    (hU : HasLaw U (expMeasure rate) P)
    (hW : HasLaw W (Measure.infinitePi (fun j => expMeasure (otherRates j))) P)
    (hIndep : U ⟂ᵢ[P] W) (t : ℝ) :
    P {ω | t ≤ U ω ∧ ∀ j, U ω < W ω j} =
      ∫⁻ x, (if t ≤ x then
        ∏' j, expMeasure (otherRates j) (Ioi x) else 0) ∂expMeasure rate := by
  let μOther : ℕ → Measure ℝ := fun j => expMeasure (otherRates j)
  letI : ∀ j, IsProbabilityMeasure (μOther j) := fun j =>
    ProbabilityTheory.isProbabilityMeasure_expMeasure (hOtherRates j)
  letI : IsProbabilityMeasure (Measure.infinitePi μOther) := inferInstance
  let S : Set (ℝ × (ℕ → ℝ)) :=
    {p | t ≤ p.1 ∧ ∀ j, p.1 < p.2 j}
  have hS : MeasurableSet S := by
    have hThreshold : MeasurableSet {p : ℝ × (ℕ → ℝ) | t ≤ p.1} := by
      exact measurableSet_le measurable_const measurable_fst
    have hQueues : MeasurableSet
        {p : ℝ × (ℕ → ℝ) | ∀ j, p.1 < p.2 j} := by
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun j =>
        measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)
    change MeasurableSet
      ({p : ℝ × (ℕ → ℝ) | t ≤ p.1} ∩
        {p : ℝ × (ℕ → ℝ) | ∀ j, p.1 < p.2 j})
    exact hThreshold.inter hQueues
  have hPair : HasLaw (fun ω => (U ω, W ω))
      ((expMeasure rate).prod (Measure.infinitePi μOther)) P :=
    hIndep.hasLaw_prod hU hW
  have hsection (x : ℝ) :
      (Measure.infinitePi μOther) (Prod.mk x ⁻¹' S) =
        if t ≤ x then ∏' j, μOther j (Ioi x) else 0 := by
    by_cases htx : t ≤ x
    · have hpre : Prod.mk x ⁻¹' S = Set.univ.pi (fun _ : ℕ => Ioi x) := by
        ext w
        simp [S, htx]
      rw [hpre, Measure.infinitePi_pi_univ]
      · simp [htx]
      · intro j
        exact measurableSet_Ioi
    · have hpre : Prod.mk x ⁻¹' S = ∅ := by
        ext w
        simp [S, htx]
      rw [hpre]
      simp [htx]
  calc
    P {ω | t ≤ U ω ∧ ∀ j, U ω < W ω j} =
        ((expMeasure rate).prod (Measure.infinitePi μOther)) S := by
          have hpre : {ω | t ≤ U ω ∧ ∀ j, U ω < W ω j} =
              (fun ω => (U ω, W ω)) ⁻¹' S := by
            ext ω
            simp [S]
          rw [hpre]
          exact hPair.measure_eq hS
    _ = ∫⁻ x, (Measure.infinitePi μOther) (Prod.mk x ⁻¹' S)
        ∂expMeasure rate := by
          rw [Measure.prod_apply hS]
    _ = ∫⁻ x, (if t ≤ x then
        ∏' j, expMeasure (otherRates j) (Ioi x) else 0) ∂expMeasure rate := by
          apply lintegral_congr_ae
          filter_upwards with x
          rw [hsection x]

end ProSto.Poisson
