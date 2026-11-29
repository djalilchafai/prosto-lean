import Mathlib.Probability.Martingale.Basic

/-!
# The two-step stopping time in the martingale characterization

Source: `ch-martingales.tex`, theorem “Caractérisation des martingales ou
réciproque du théorème d'arrêt”, converse proof, lines 886–902. For
`A ∈ ℱ n`, the source uses `T = n 1_A + (n+1) 1_{Aᶜ}` and compares it with
the constant stopping time `n+1`. This file formalizes that exact stopping
time, verifies the stopping-time and boundedness conditions, and proves its
terminal value and the resulting integral split. It does not assemble the
full converse theorem.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The random time used in the converse of the course's stopping theorem:
stop at `n` on `A` and at `n+1` on its complement. -/
noncomputable def twoStepStoppingTime {Ω : Type*} (A : Set Ω) (n : ℕ) (ω : Ω) : ℕ := by
  classical
  exact if ω ∈ A then n else n + 1

/-- The piecewise terminal value written in the course as
`X_n 1_A + X_{n+1} 1_{Aᶜ}`. -/
noncomputable def twoStepTerminalValue {Ω : Type*}
    (X : ℕ → Ω → ℝ) (A : Set Ω) (n : ℕ) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ A then X n ω else X (n + 1) ω

/-- The indicator-sum expression for the same terminal value, matching the
displayed formula in the source proof. -/
noncomputable def twoStepIndicatorSplit {Ω : Type*}
    (X : ℕ → Ω → ℝ) (A : Set Ω) (n : ℕ) (ω : Ω) : ℝ := by
  classical
  exact X n ω * A.indicator (fun _ => (1 : ℝ)) ω +
    X (n + 1) ω * Aᶜ.indicator (fun _ => (1 : ℝ)) ω

/-- The two-step time is a stopping time when `A` is known at time `n`. -/
theorem twoStepStoppingTime_isStoppingTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (A : Set Ω) (n : ℕ)
    (hA : MeasurableSet[ℱ n] A) :
    ∀ k, MeasurableSet[ℱ k] {ω | twoStepStoppingTime A n ω ≤ k} := by
  classical
  intro k
  by_cases hkn : k < n
  · have hempty : {ω | twoStepStoppingTime A n ω ≤ k} = ∅ := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [twoStepStoppingTime, hω] <;> omega
    rw [hempty]
    simp
  · by_cases hkeq : k = n
    · subst k
      have hset : {ω | twoStepStoppingTime A n ω ≤ n} = A := by
        ext ω
        by_cases hω : ω ∈ A <;> simp [twoStepStoppingTime, hω]
      rw [hset]
      exact hA
    · have hkn' : n + 1 ≤ k := by omega
      have huniv : {ω | twoStepStoppingTime A n ω ≤ k} = Set.univ := by
        ext ω
        by_cases hω : ω ∈ A <;> simp [twoStepStoppingTime, hω] <;> omega
      rw [huniv]
      exact MeasurableSet.univ

/-- The stopping time is pointwise bounded by `n+1`, matching the bounded
stopping-time hypothesis in the source theorem. -/
theorem twoStepStoppingTime_bounded
    {Ω : Type*} (A : Set Ω) (n : ℕ) (ω : Ω) :
    twoStepStoppingTime A n ω ≤ n + 1 := by
  classical
  simp only [twoStepStoppingTime]
  split_ifs <;> omega

/-- Evaluating the process at the source's two-step stopping time gives the
piecewise terminal value displayed in the proof. -/
theorem process_at_twoStepStoppingTime
    {Ω : Type*} (X : ℕ → Ω → ℝ) (A : Set Ω) (n : ℕ) :
    (fun ω => X (twoStepStoppingTime A n ω) ω) =
      twoStepTerminalValue X A n := by
  classical
  funext ω
  by_cases hω : ω ∈ A <;> simp [twoStepStoppingTime, twoStepTerminalValue, hω]

/-- On the event and its complement, the stopped value is exactly the source's
indicator-sum expression. -/
theorem twoStepTerminalValue_eq_indicatorSplit
    {Ω : Type*} (X : ℕ → Ω → ℝ) (A : Set Ω) (n : ℕ) :
    twoStepTerminalValue X A n = twoStepIndicatorSplit X A n := by
  classical
  funext ω
  by_cases hω : ω ∈ A <;>
    simp [twoStepTerminalValue, twoStepIndicatorSplit, hω]

/-- The expectation at the two-step stopping time is the integral of the
source's split expression `X_n 1_A + X_{n+1} 1_{Aᶜ}`. -/
theorem integral_process_at_twoStepStoppingTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (A : Set Ω) (n : ℕ) :
    (∫ ω, X (twoStepStoppingTime A n ω) ω ∂μ) =
      ∫ ω, twoStepIndicatorSplit X A n ω ∂μ := by
  classical
  calc
    (∫ ω, X (twoStepStoppingTime A n ω) ω ∂μ) =
        ∫ ω, twoStepTerminalValue X A n ω ∂μ := by
          rw [process_at_twoStepStoppingTime]
    _ = ∫ ω, twoStepIndicatorSplit X A n ω ∂μ := by
          rw [twoStepTerminalValue_eq_indicatorSplit]

/-- If all bounded stopping times have expectation equal to the initial
expectation, the source's comparison of the two-step time with the constant
time `n+1` yields its displayed expectation identity. The full martingale
characterization additionally needs the integrability/adaptedness hypotheses
and the subsequent conditional-expectation characterization. -/
theorem twoStep_expectation_from_bounded_stopping_hypothesis
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (A : Set Ω) (n : ℕ)
    (hA : MeasurableSet[ℱ n] A)
    (hBoundedStop : ∀ (T : Ω → ℕ),
      (∀ k, MeasurableSet[ℱ k] {ω | T ω ≤ k}) →
      (∀ ω, T ω ≤ n + 1) →
      (∫ ω, X (T ω) ω ∂μ) = ∫ ω, X 0 ω ∂μ) :
    (∫ ω, X (n + 1) ω ∂μ) =
      ∫ ω, twoStepIndicatorSplit X A n ω ∂μ := by
  classical
  have hconst := hBoundedStop (fun _ => n + 1)
    (by intro k; by_cases hk : n + 1 ≤ k
        · simp [hk]
        · have : {ω : Ω | n + 1 ≤ k} = ∅ := by ext ω; simp [hk]
          rw [this]
          simp)
    (by intro ω; rfl)
  have htwo := hBoundedStop (twoStepStoppingTime A n)
    (twoStepStoppingTime_isStoppingTime ℱ A n hA)
    (twoStepStoppingTime_bounded A n)
  calc
    (∫ ω, X (n + 1) ω ∂μ) = ∫ ω, X 0 ω ∂μ := by simpa using hconst
    _ = ∫ ω, X (twoStepStoppingTime A n ω) ω ∂μ := htwo.symm
    _ = ∫ ω, twoStepIndicatorSplit X A n ω ∂μ :=
      integral_process_at_twoStepStoppingTime μ X A n

end ProSto.Martingales
