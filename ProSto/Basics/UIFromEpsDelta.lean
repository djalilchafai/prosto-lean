import Mathlib

/-!
# Uniform integrability from the epsilon-delta criterion

This module formalizes only (ii) → (i) in theorem `ui` of
`ch-rappels.tex` (lines 670–893). It follows the source: use the uniform
first-moment bound and Markov's inequality on each tail event, then apply
uniform absolute continuity to that event.
-/

open MeasureTheory Set
open scoped ENNReal

namespace ProSto.Basics.UIFromEpsDelta

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Tail integral with the inclusive event `R ≤ X`. -/
noncomputable def tailIntegral (μ : Measure Ω) (X : Ω → NNReal) (R : NNReal) : ENNReal :=
  ∫⁻ ω, (if R ≤ X ω then (X ω : ENNReal) else 0) ∂μ

/-- First moment restricted to a measurable event. -/
noncomputable def eventIntegral (μ : Measure Ω) (X : Ω → NNReal) (A : Set Ω) : ENNReal := by
  classical
  exact ∫⁻ ω, (if ω ∈ A then (X ω : ENNReal) else 0) ∂μ

/-- Criterion (ii), including uniform boundedness of the first moments. -/
def EpsilonDeltaCriterion (μ : Measure Ω) (X : ι → Ω → NNReal) : Prop :=
  (∃ C : ENNReal, C < ∞ ∧ ∀ i, ∫⁻ ω, (X i ω : ENNReal) ∂μ ≤ C) ∧
  ∀ ε : NNReal, 0 < ε → ∃ δ : ENNReal, 0 < δ ∧
    ∀ A : Set Ω, MeasurableSet A → μ A ≤ δ → ∀ i, eventIntegral μ (X i) A ≤ ε

/-- Criterion (i), in the source's first-moment tail formulation. -/
def TailCriterion (μ : Measure Ω) (X : ι → Ω → NNReal) : Prop :=
  ∀ ε : NNReal, 0 < ε → ∃ R : NNReal, ∀ i, tailIntegral μ (X i) R ≤ ε

/-- The direction (ii) → (i), using Markov on `{R ≤ X j}` and then applying
the epsilon-delta premise to this measurable tail event. -/
theorem epsilonDelta_implies_tailCriterion
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → NNReal}
    (hXmeas : ∀ i, Measurable (X i))
    (hED : EpsilonDeltaCriterion μ X) : TailCriterion μ X := by
  classical
  rcases hED with ⟨⟨C, hCfinite, hMoment⟩, hAC⟩
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := hAC ε hε
  let δ₀ : ENNReal := min δ 1
  have hδ₀pos : 0 < δ₀ := by
    dsimp [δ₀]
    exact lt_min hδpos (by norm_num)
  have hδ₀top : δ₀ < ∞ := by
    dsimp [δ₀]
    exact lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  have hδ₀le : δ₀ ≤ δ := by
    dsimp [δ₀]
    exact min_le_left _ _
  let d : NNReal := δ₀.toNNReal
  have hdpos : 0 < d := by
    dsimp [d]
    exact ENNReal.toNNReal_pos hδ₀pos.ne' hδ₀top.ne
  let m : NNReal := C.toNNReal
  let R : NNReal := m / d + 1
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hCM : C = (m : ENNReal) := by
    dsimp [m]
    exact (ENNReal.coe_toNNReal hCfinite.ne).symm
  have hδcast : (d : ENNReal) = δ₀ := by
    dsimp [d]
    exact ENNReal.coe_toNNReal hδ₀top.ne
  have hprod : C ≤ δ₀ * (R : ENNReal) := by
    rw [hCM, ← hδcast]
    apply ENNReal.coe_le_coe.mpr
    dsimp [R]
    have hdiv : (m / d) * d = m := div_mul_cancel₀ m hdpos.ne'
    calc
      m = (m / d) * d := hdiv.symm
      _ ≤ (m / d + 1) * d := by
        gcongr
        exact le_add_of_nonneg_right (by norm_num : (0 : NNReal) ≤ 1)
      _ = d * (m / d + 1) := by rw [mul_comm]
  have hmarkov (j : ι) : μ {ω | R ≤ X j ω} ≤ δ := by
    let E : Set Ω := {ω | R ≤ X j ω}
    have hEmeas : MeasurableSet E := by
      exact measurableSet_le measurable_const (hXmeas j)
    have hMarkov : μ E ≤ (∫⁻ ω, (X j ω : ENNReal) ∂μ) / (R : ENNReal) := by
      simpa [E] using (MeasureTheory.meas_ge_le_lintegral_div (μ := μ)
        ((Measurable.coe_nnreal_ennreal (hXmeas j)).aemeasurable)
        (ENNReal.coe_ne_zero.mpr hRpos.ne') ENNReal.coe_ne_top)
    have hBound : (∫⁻ ω, (X j ω : ENNReal) ∂μ) / (R : ENNReal) ≤ δ₀ := by
      apply (ENNReal.div_le_iff (ENNReal.coe_ne_zero.mpr hRpos.ne') ENNReal.coe_ne_top).2
      exact le_trans (hMoment j) hprod
    exact le_trans (le_trans hMarkov hBound) hδ₀le
  have hCross : ∀ i j, eventIntegral μ (X i) {ω | R ≤ X j ω} ≤ ε := by
    intro i j
    let E : Set Ω := {ω | R ≤ X j ω}
    have hEmeas : MeasurableSet E := by
      exact measurableSet_le measurable_const (hXmeas j)
    have hEprob : μ E ≤ δ := by simpa [E] using hmarkov j
    have hEvent := hδ E hEmeas hEprob i
    change eventIntegral μ (X i) E ≤ ε at hEvent
    unfold eventIntegral at hEvent
    unfold eventIntegral
    simpa [E, Set.mem_ofPred_eq] using hEvent
  refine ⟨R, ?_⟩
  intro i
  have hEvent := hCross i i
  change eventIntegral μ (X i) {ω | R ≤ X i ω} ≤ ε at hEvent
  unfold tailIntegral
  unfold eventIntegral at hEvent
  exact hEvent

end ProSto.Basics.UIFromEpsDelta
