import ProSto.Martingales.DoobDecompositionUniqueness

/-!
# The compensator of a submartingale

Source: `ch-martingales.tex`, theorem `doobdecomp` (ii), lines 1462–1469.
For the source's finite conditional-increment sum `doobPredictableCandidate`,
we prove that each increment is the conditional expectation of the increment
of `X`, hence is nonnegative for a submartingale. Consequently the candidate
starts at zero, is nonnegative and increasing almost surely, and its
nonnegative-real embedding has an increasing `ENNReal` limit. This module does
not assert the full Doob decomposition.
-/

open MeasureTheory
open Filter
open scoped ENNReal Topology BigOperators

namespace ProSto.Martingales

/-- The increment of the source compensator is the conditional expectation
of the corresponding increment of the submartingale. -/
theorem doobPredictableCandidate_increment_eq_condExp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (n : ℕ) :
    (fun ω => doobPredictableCandidate ℱ μ X (n + 1) ω -
      doobPredictableCandidate ℱ μ X n ω) =ᵐ[μ]
      μ[(fun ω => X (n + 1) ω - X n ω) | ℱ n] := by
  have hsum (ω : Ω) : doobPredictableCandidate ℱ μ X (n + 1) ω =
      doobPredictableCandidate ℱ μ X n ω +
        μ[(fun ω => X (n + 1) ω - X n ω) | ℱ n] ω := by
    simp [doobPredictableCandidate, Finset.sum_range_succ]
  filter_upwards [Filter.Eventually.of_forall hsum] with ω hω
  rw [hω]
  ring

/-- A submartingale has nonnegative compensator increments almost surely. -/
theorem doobPredictableCandidate_increment_nonneg_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ) (n : ℕ) :
    0 ≤ᵐ[μ] fun ω =>
      doobPredictableCandidate ℱ μ X (n + 1) ω -
        doobPredictableCandidate ℱ μ X n ω := by
  have hcond : 0 ≤ᵐ[μ]
      μ[(fun ω => X (n + 1) ω - X n ω) | ℱ n] := by
    rcases hX with ⟨hadapt, hsubmart, hintegrable⟩
    have hsub : μ[(fun ω => X (n + 1) ω - X n ω) | ℱ n] =ᵐ[μ]
        μ[X (n + 1) | ℱ n] - μ[X n | ℱ n] :=
      condExp_sub (hintegrable (n + 1)) (hintegrable n) (ℱ n)
    have hnext := hsubmart n (n + 1) (show n ≤ n + 1 by omega)
    have hprevEq := condExp_of_stronglyMeasurable (ℱ.le n)
      (hadapt n) (hintegrable n)
    have hprev : μ[X n | ℱ n] =ᵐ[μ] X n :=
      Filter.Eventually.of_forall fun ω => congrFun hprevEq ω
    filter_upwards [hsub, hnext, hprev] with ω hsubω hnextω hprevω
    change μ[(fun ω => X (n + 1) ω - X n ω) | ℱ n] ω =
      μ[X (n + 1) | ℱ n] ω - μ[X n | ℱ n] ω at hsubω
    change μ[X (n + 1) | ℱ n] ω ≥ X n ω at hnextω
    change μ[X n | ℱ n] ω = X n ω at hprevω
    rw [hprevω] at hsubω
    rw [hsubω]
    exact sub_nonneg.mpr hnextω
  filter_upwards [hcond, doobPredictableCandidate_increment_eq_condExp ℱ X n]
    with ω hcondω heqω
  rw [heqω]
  exact hcondω

/-- The finite source compensator starts at zero. -/
theorem doobPredictableCandidate_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) :
    doobPredictableCandidate ℱ μ X 0 = 0 := by
  funext ω
  simp [doobPredictableCandidate]

/-- Almost surely, the source compensator is nonnegative and increasing. -/
theorem doobPredictableCandidate_increasing_and_nonneg_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ) :
    ∀ᵐ ω ∂μ,
      Monotone (fun n => doobPredictableCandidate ℱ μ X n ω) ∧
        ∀ n, 0 ≤ doobPredictableCandidate ℱ μ X n ω := by
  have hsteps : ∀ n, ∀ᵐ ω ∂μ,
      0 ≤ doobPredictableCandidate ℱ μ X (n + 1) ω -
        doobPredictableCandidate ℱ μ X n ω :=
    fun n => doobPredictableCandidate_increment_nonneg_ae ℱ X hX n
  filter_upwards [ae_all_iff.mpr hsteps] with ω hstepsω
  have hmono : Monotone (fun n => doobPredictableCandidate ℱ μ X n ω) := by
    intro i j hij
    induction j with
    | zero =>
        have : i = 0 := by omega
        subst i
        exact le_rfl
    | succ j ih =>
        by_cases h : i ≤ j
        · exact le_trans (ih h) (by
            have := hstepsω j
            linarith)
        · have : i = j + 1 := by omega
          subst i
          exact le_rfl
  have hnonneg : ∀ n, 0 ≤ doobPredictableCandidate ℱ μ X n ω := by
    intro n
    have := hmono (show 0 ≤ n by omega)
    simpa [doobPredictableCandidate] using this
  exact ⟨hmono, hnonneg⟩

/-- The `ENNReal` supremum of the nonnegative finite compensators. -/
noncomputable def doobPredictableCandidateInfinity
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (doobPredictableCandidate ℱ μ X n ω)

/-- The nonnegative compensator values increase to their `ENNReal` supremum
almost surely, the limit used in the source's notation `A∞`. -/
theorem doobPredictableCandidate_tendsto_infinity_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => ENNReal.ofReal (doobPredictableCandidate ℱ μ X n ω))
        atTop (𝓝 (doobPredictableCandidateInfinity (μ := μ) ℱ X ω)) := by
  filter_upwards [doobPredictableCandidate_increasing_and_nonneg_ae ℱ X hX]
    with ω hω
  have hmono : Monotone (fun n =>
      ENNReal.ofReal (doobPredictableCandidate ℱ μ X n ω)) := by
    intro i j hij
    exact ENNReal.ofReal_le_ofReal (hω.1 hij)
  exact tendsto_atTop_iSup hmono

end ProSto.Martingales
