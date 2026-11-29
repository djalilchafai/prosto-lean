import ProSto.Martingales.BoundedStoppingCharacterizationStep
import ProSto.Martingales.DoobBoundedStoppingExpectation

/-!
# Converse direction of the bounded stopping-time characterization

Source: `ch-martingales.tex`, theorem “Caractérisation des martingales ou
réciproque du théorème d'arrêt”, lines 886–902. This module assembles the
source's two stopping times and the resulting integral identities into the
martingale characterization. The converse proof follows the source's
indicator split; the forward direction uses the course's bounded stopping
theorem as an explicit hypothesis.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The source's two-step stopping-time comparison gives equal integrals on
every event known at time `n`. -/
theorem setIntegral_succ_eq_of_boundedStoppingExpectation
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hIntegrable : ∀ n, Integrable (X n) μ)
    (hStop : ∀ (T : Ω → ℕ),
      (∀ k, MeasurableSet[ℱ k] {ω | T ω ≤ k}) →
      (∃ N, ∀ᵐ ω ∂μ, T ω ≤ N) →
      (∫ ω, X (T ω) ω ∂μ) = ∫ ω, X 0 ω ∂μ)
    (n : ℕ) (A : Set Ω) (hA : MeasurableSet[ℱ n] A) :
    ∫ ω in A, X n ω ∂μ = ∫ ω in A, X (n + 1) ω ∂μ := by
  classical
  have hA' : MeasurableSet A := (ℱ.le n) A hA
  have hstop := twoStep_expectation_from_bounded_stopping_hypothesis μ ℱ X A n hA
    (fun T hT hBound => hStop T hT ⟨n + 1, Filter.Eventually.of_forall hBound⟩)
  have hsplit : ∫ ω, X (n + 1) ω ∂μ =
      ∫ ω, twoStepIndicatorSplit X A n ω ∂μ := hstop
  have hsplit' : ∫ ω, X (n + 1) ω ∂μ =
      (∫ ω in A, X n ω ∂μ) + (∫ ω in Aᶜ, X (n + 1) ω ∂μ) := by
    rw [hsplit]
    simp only [twoStepIndicatorSplit]
    rw [integral_add]
    · rw [← integral_indicator hA', ← integral_indicator hA'.compl]
      congr 1 <;> apply integral_congr_ae <;>
        filter_upwards [] with ω <;>
        by_cases hω : ω ∈ A <;>
        simp [hω]
    · have hterm : (fun ω => X n ω * A.indicator (fun _ => (1 : ℝ)) ω) =
          A.indicator (X n) := by
        funext ω
        by_cases hω : ω ∈ A <;> simp [hω]
      rw [hterm]
      exact (hIntegrable n).indicator hA'
    · have hterm : (fun ω => X (n + 1) ω * Aᶜ.indicator (fun _ => (1 : ℝ)) ω) =
          Aᶜ.indicator (X (n + 1)) := by
        funext ω
        by_cases hω : ω ∈ Aᶜ <;> simp [hω]
      rw [hterm]
      exact (hIntegrable (n + 1)).indicator hA'.compl
  have htotal := integral_add_compl hA' (hIntegrable (n + 1))
  linarith

/-- The converse implication in the course's characterization: if an adapted,
integrable process preserves expectation at every bounded stopping time, then
it is a martingale. The proof uses exactly the source's two-step stopping time
and then the set-integral characterization of martingales. -/
theorem martingale_of_boundedStoppingExpectation
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hAdapted : StronglyAdapted ℱ X)
    (hIntegrable : ∀ n, Integrable (X n) μ)
    (hStop : ∀ (T : Ω → ℕ),
      (∀ k, MeasurableSet[ℱ k] {ω | T ω ≤ k}) →
      (∃ N, ∀ᵐ ω ∂μ, T ω ≤ N) →
      (∫ ω, X (T ω) ω ∂μ) = ∫ ω, X 0 ω ∂μ) :
    Martingale X ℱ μ := by
  apply martingale_of_setIntegral_eq_succ hAdapted hIntegrable
  intro n A hA
  exact setIntegral_succ_eq_of_boundedStoppingExpectation μ ℱ X
    hIntegrable hStop n A hA

/-- The full equivalence from the course. The forward direction invokes the
course's bounded stopping theorem; the reverse direction is the explicit
two-step stopping-time argument above. Stopping times are `ℕ`-valued and bounded
almost surely. -/
theorem martingale_iff_boundedStoppingExpectation
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) :
    Martingale X ℱ μ ↔
      StronglyAdapted ℱ X ∧ (∀ n, Integrable (X n) μ) ∧
      (∀ (T : Ω → ℕ),
        (∀ k, MeasurableSet[ℱ k] {ω | T ω ≤ k}) →
        (∃ N, ∀ᵐ ω ∂μ, T ω ≤ N) →
        (∫ ω, X (T ω) ω ∂μ) = ∫ ω, X 0 ω ∂μ) := by
  constructor
  · intro hM
    refine ⟨hM.stronglyAdapted, fun n => hM.integrable n, ?_⟩
    intro T hT ⟨N, hN⟩
    exact (bounded_stopping_integral_eq μ ℱ X hM T hT N
      hN).2
  · rintro ⟨hAdapted, hIntegrable, hStop⟩
    exact martingale_of_boundedStoppingExpectation μ ℱ X
      hAdapted hIntegrable hStop

end ProSto.Martingales
