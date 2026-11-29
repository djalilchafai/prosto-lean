import Mathlib

/-!
# First-moment and event bounds from uniform tail integrability

This module formalizes only the direction (i) → (ii) in theorem `ui` of
`ch-rappels.tex` (lines 670–893). It follows the source decomposition at a
fixed threshold. Variables are nonnegative measurable `NNReal`-valued maps;
expectations are represented by `lintegral`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace ProSto.Basics.UIBoundsFromTails

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The first-moment tail at threshold `R`, with the source's inclusive tail. -/
noncomputable def tailIntegral (μ : Measure Ω) (X : Ω → NNReal) (R : NNReal) : ENNReal :=
  ∫⁻ ω, (if R ≤ X ω then (X ω : ENNReal) else 0) ∂μ

/-- The first moment restricted to an event. -/
noncomputable def eventIntegral (μ : Measure Ω) (X : Ω → NNReal) (A : Set Ω) : ENNReal := by
  classical
  exact ∫⁻ ω, (if ω ∈ A then (X ω : ENNReal) else 0) ∂μ

/-- Tail criterion (i), in nonnegative-variable notation. -/
def TailCriterion (μ : Measure Ω) (X : ι → Ω → NNReal) : Prop :=
  ∀ ε : NNReal, 0 < ε → ∃ R : NNReal, ∀ i, tailIntegral μ (X i) R ≤ ε

/-- The conclusions in criterion (ii): uniform first-moment bound and
absolute continuity of the family of event-restricted first moments. -/
def BoundedAndAbsolutelyContinuous (μ : Measure Ω) (X : ι → Ω → NNReal) : Prop :=
  (∃ C : ENNReal, C < ∞ ∧ ∀ i, ∫⁻ ω, (X i ω : ENNReal) ∂μ ≤ C) ∧
  ∀ ε : NNReal, 0 < ε → ∃ δ : ENNReal, 0 < δ ∧
    ∀ A : Set Ω, MeasurableSet A → μ A ≤ δ → ∀ i, eventIntegral μ (X i) A ≤ ε

private theorem tail_mono {μ : Measure Ω} {X : Ω → NNReal} {R S : NNReal}
    (hRS : R ≤ S) : tailIntegral μ X S ≤ tailIntegral μ X R := by
  unfold tailIntegral
  apply lintegral_mono
  intro ω
  by_cases hS : S ≤ X ω
  · have hR : R ≤ X ω := le_trans hRS hS
    simp [hS, hR]
  · simp [hS]

/-- A uniform tail bound implies both conclusions in the source's criterion
(ii). The first bound uses the threshold 1; the event estimate uses the
source's split into `X < R` and `X ≥ R`. -/
theorem tailCriterion_implies_boundedAndAbsolutelyContinuous
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → NNReal}
    (_hXmeas : ∀ i, Measurable (X i))
    (hTail : TailCriterion μ X) : BoundedAndAbsolutelyContinuous μ X := by
  classical
  constructor
  · obtain ⟨R, hR⟩ := hTail 1 (by norm_num)
    refine ⟨(R : ENNReal) + 1, by simp, ?_⟩
    intro i
    have hpoint : ∀ ω, (X i ω : ENNReal) ≤ (R : ENNReal) +
        (if R ≤ X i ω then (X i ω : ENNReal) else 0) := by
      intro ω
      by_cases hω : R ≤ X i ω
      · simp [hω]
      · have hlt : X i ω < R := lt_of_not_ge hω
        have hcast : (X i ω : ENNReal) ≤ R := by exact_mod_cast hlt.le
        simpa [hω] using hcast
    calc
      ∫⁻ ω, (X i ω : ENNReal) ∂μ ≤
          ∫⁻ ω, (R + if R ≤ X i ω then (X i ω : ENNReal) else 0) ∂μ :=
            lintegral_mono hpoint
      _ = (R : ENNReal) + tailIntegral μ (X i) R := by
        rw [lintegral_add_left]
        · simp [tailIntegral, IsProbabilityMeasure.measure_univ]
        · exact measurable_const
      _ ≤ (R : ENNReal) + 1 := by
        simpa [add_comm] using add_le_add_left (hR i) (R : ENNReal)
  · intro ε hε
    let η : NNReal := ε / 2
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨R₀, hR₀⟩ := hTail η hη
    let R : NNReal := max R₀ 1
    have hRpos : 0 < R := by dsimp [R]; positivity
    have htail (i : ι) : tailIntegral μ (X i) R ≤ η :=
      le_trans (tail_mono (le_max_left _ _)) (hR₀ i)
    let δ : ENNReal := ((η : ENNReal) / (R : ENNReal))
    have hδpos : 0 < δ := by
      dsimp [δ]
      exact ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hη.ne') (ENNReal.coe_ne_top)
    refine ⟨δ, hδpos, ?_⟩
    intro A hAmeas hA i
    have hpoint : ∀ ω,
        (if ω ∈ A then (X i ω : ENNReal) else 0) ≤
          (if ω ∈ A then (R : ENNReal) else 0) +
            (if R ≤ X i ω then (X i ω : ENNReal) else 0) := by
      intro ω
      by_cases hAω : ω ∈ A
      · by_cases hRω : R ≤ X i ω
        · simp [hAω, hRω]
        · have hxR : X i ω < R := lt_of_not_ge hRω
          have hxR' : (X i ω : ENNReal) ≤ R := by exact_mod_cast hxR.le
          simpa [hAω, hRω] using hxR'
      · simp [hAω]
    have hsplit := lintegral_mono (μ := μ) hpoint
    have hfirst :
        (∫⁻ ω, (if ω ∈ A then (R : ENNReal) else 0) ∂μ) =
          (R : ENNReal) * μ A := by
      rw [show (fun ω => if ω ∈ A then (R : ENNReal) else 0) =
          A.indicator (fun _ => (R : ENNReal)) by rfl]
      rw [lintegral_indicator hAmeas]
      rw [setLIntegral_const]
    have hfirstle : (R : ENNReal) * μ A ≤ η := by
      have hmul := ENNReal.mul_le_of_le_div hA
      simpa [mul_comm] using hmul
    calc
      eventIntegral μ (X i) A ≤
          (∫⁻ ω, (if ω ∈ A then (R : ENNReal) else 0) ∂μ) + tailIntegral μ (X i) R := by
            unfold eventIntegral
            calc
              (∫⁻ ω, (if ω ∈ A then (X i ω : ENNReal) else 0) ∂μ) ≤
                  ∫⁻ ω, (if ω ∈ A then (R : ENNReal) else 0) +
                    (if R ≤ X i ω then (X i ω : ENNReal) else 0) ∂μ := hsplit
              _ = _ := by
                rw [lintegral_add_left]
                · rfl
                · exact measurable_const.indicator hAmeas
      _ = (R : ENNReal) * μ A + tailIntegral μ (X i) R := by rw [hfirst]
      _ ≤ η + η := add_le_add hfirstle (htail i)
      _ = ε := by simp [η]

end ProSto.Basics.UIBoundsFromTails
