import Mathlib.Probability.Martingale.Basic

/-!
# Backward Snell recursion on a finite horizon

Source: `ch-martingales.tex`, proof of item (i) of theorem `snell`, lines
995–1003. The value at the terminal time is the terminal payoff. Before the
terminal time, the source defines the value as the maximum of the current
payoff and the conditional expectation of the next value. This file starts
with that exact recursion; the finite-horizon integrability and adaptation
induction is recorded separately below.
-/

open MeasureTheory
open scoped MeasureTheory

namespace ProSto.Martingales

/-- The source's backward Snell recursion, extended constantly after the
terminal horizon. The extension lets Mathlib's natural-indexed
`Supermartingale` interface be used without changing any coordinate up to N. -/
noncomputable def snellBackwardValue
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N : ℕ) : ℕ → Ω → ℝ :=
  fun n ω => if hn : n < N then
    max (X n ω) (μ[snellBackwardValue μ ℱ X N (n + 1) | ℱ n] ω)
  else X N ω
termination_by n => N - n
decreasing_by omega

/-- Before the terminal time, one coordinate of the recursion is the
source's maximum of the payoff and the next conditional value. -/
theorem snellBackwardValue_eq_before
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N n : ℕ)
    (hn : n < N) :
    snellBackwardValue μ ℱ X N n =
      fun ω => max (X n ω) (μ[snellBackwardValue μ ℱ X N (n + 1) | ℱ n] ω) := by
  funext ω
  rw [snellBackwardValue.eq_1, dite_eq_left hn]

/-- At and after the terminal time, the constant extension equals `X_N`. -/
theorem snellBackwardValue_eq_after
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N n : ℕ)
    (hn : N ≤ n) :
    snellBackwardValue μ ℱ X N n = fun ω => X N ω := by
  funext ω
  rw [snellBackwardValue.eq_1, dite_eq_right (by omega)]

/-- The recursively defined process majorizes each payoff through the finite
horizon, as asserted in item (i) of the source theorem. -/
theorem snellBackwardValue_majorizes
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N n : ℕ)
    (hn : n ≤ N) : ∀ ω, X n ω ≤ snellBackwardValue μ ℱ X N n ω := by
  by_cases hnlt : n < N
  · intro ω
    rw [snellBackwardValue_eq_before μ ℱ X N n hnlt]
    exact le_max_left _ _
  · have hEq : n = N := by omega
    subst n
    intro ω
    rw [snellBackwardValue_eq_after μ ℱ X N N le_rfl]

/-- Backward induction along the finite horizon shows that every value made by
the source recurrence is integrable. -/
theorem snellBackwardValue_integrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N : ℕ)
    (hXint : ∀ n, n ≤ N → Integrable (X n) μ) :
    ∀ n, Integrable (snellBackwardValue μ ℱ X N n) μ := by
  intro n
  by_cases hn : n ≤ N
  · have hrec : ∀ k n, n ≤ N → N - n = k →
        Integrable (snellBackwardValue μ ℱ X N n) μ := by
      intro k
      induction k with
      | zero =>
          intro n hn hdiff
          have hEq : n = N := by omega
          subst n
          rw [snellBackwardValue_eq_after μ ℱ X N N le_rfl]
          exact hXint N le_rfl
      | succ k ih =>
          intro n hn hdiff
          have hnlt : n < N := by omega
          have hnext : n + 1 ≤ N := by omega
          have hnextDiff : N - (n + 1) = k := by omega
          have hnextInt := ih (n + 1) hnext hnextDiff
          rw [snellBackwardValue_eq_before μ ℱ X N n hnlt]
          exact (hXint n hn).sup integrable_condExp
    exact hrec (N - n) n hn rfl
  · have hNint := hXint N le_rfl
    have hNle : N ≤ n := by omega
    rw [snellBackwardValue_eq_after μ ℱ X N n hNle]
    exact hNint

/-- The finite-horizon backward recursion of the course gives a supermartingale
after it is extended constantly by its terminal value. The one-step
supermartingale inequality is exactly the defining `max` in the source. -/
theorem snellBackwardValue_supermartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (N : ℕ)
    (hXadapted : ∀ n, n ≤ N → StronglyMeasurable[ℱ n] (X n))
    (hXint : ∀ n, n ≤ N → Integrable (X n) μ) :
    Supermartingale (snellBackwardValue μ ℱ X N) ℱ μ := by
  let Y := snellBackwardValue μ ℱ X N
  have hYint : ∀ n, Integrable (Y n) μ :=
    snellBackwardValue_integrable μ ℱ X N hXint
  have hYadapted : StronglyAdapted ℱ Y := by
    intro n
    dsimp [Y]
    by_cases hn : n < N
    · rw [snellBackwardValue_eq_before μ ℱ X N n hn]
      have hCE : StronglyMeasurable[ℱ n]
          (μ[snellBackwardValue μ ℱ X N (n + 1) | ℱ n]) :=
        stronglyMeasurable_condExp (m := ℱ n) (m₀ := mΩ) (μ := μ)
      exact @StronglyMeasurable.sup _ _ _ _ (ℱ n) _ _ _
        (hXadapted n (by omega)) hCE
    · have hnN : N ≤ n := by omega
      rw [snellBackwardValue_eq_after μ ℱ X N n hnN]
      exact (hXadapted N le_rfl).mono (ℱ.mono hnN)
  have hYstep : ∀ n, μ[Y (n + 1) | ℱ n] ≤ᵐ[μ] Y n := by
    intro n
    dsimp [Y]
    by_cases hn : n < N
    · filter_upwards with ω
      rw [snellBackwardValue_eq_before μ ℱ X N n hn]
      exact le_max_right _ _
    · have hnN : N ≤ n := by omega
      have hXmeas : StronglyMeasurable[ℱ n] (X N) :=
        (hXadapted N le_rfl).mono (ℱ.mono hnN)
      have hce := condExp_of_stronglyMeasurable (ℱ.le n) hXmeas (hXint N le_rfl)
      filter_upwards with ω
      rw [snellBackwardValue_eq_after μ ℱ X N (n + 1) (by omega),
        snellBackwardValue_eq_after μ ℱ X N n hnN]
      rw [hce]
  exact supermartingale_nat hYadapted hYint hYstep

end ProSto.Martingales
