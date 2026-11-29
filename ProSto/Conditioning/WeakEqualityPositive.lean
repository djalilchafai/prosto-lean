import Mathlib

/-!
# Weak equality of positive random variables

Source: `ch-conditionnement.tex`, Lemma `egalitefaible`, proof lines 126–127.

This module follows the truncation stated in the source: on
`{X ≥ Y} ∩ {Y ≤ m}`, the function `Y` is bounded, so equality of the two
integrals forces equality almost everywhere there. Taking the union over `m`
gives the first almost-everywhere inequality; exchanging `X` and `Y` gives the
other one. The source abbreviates the last step as `m → ∞`.
-/

namespace ProSto.Conditioning

open MeasureTheory

private def boundedUpperEvent {Ω : Type*} (X Y : Ω → ENNReal) (m : ℕ) : Set Ω :=
  {ω | Y ω ≤ X ω ∧ Y ω ≤ m}

/-- The source's truncation argument gives `X ≤ Y` almost everywhere.

This is the half of the positive case of `ch-conditionnement.tex`, Lemma
`egalitefaible`, using precisely the event `{X ≥ Y} ∩ {Y ≤ m}` and then the
increasing union over `m`. -/
private theorem positive_weak_equality_implies_ae_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ENNReal)
    (measurable_X : Measurable X)
    (measurable_Y : Measurable Y)
    (weak_integral_equality :
      ∀ A : Set Ω, MeasurableSet A →
        (∫⁻ ω in A, X ω ∂μ) = ∫⁻ ω in A, Y ω ∂μ) :
    X ≤ᵐ[μ] Y := by
  let event : ℕ → Set Ω := fun m => boundedUpperEvent X Y m

  have measurable_event : ∀ m, MeasurableSet (event m) := by
    intro m
    exact (measurableSet_le measurable_Y measurable_X).inter
      (measurableSet_le measurable_Y measurable_const)

  have equality_on_each_event : ∀ m, ∀ᵐ ω ∂μ, ω ∈ event m → X ω = Y ω := by
    intro m
    let A : Set Ω := event m
    have hA : MeasurableSet A := measurable_event m
    let restrictedMeasure : Measure Ω := μ.restrict A

    have Y_bounded_on_A : ∀ᵐ ω ∂restrictedMeasure, Y ω ≤ m := by
      filter_upwards [ae_restrict_mem hA] with ω hω
      exact hω.2

    have integral_Y_ne_top : lintegral restrictedMeasure Y ≠ (⊤ : ENNReal) := by
      apply ne_of_lt
      calc
        lintegral restrictedMeasure Y
            ≤ lintegral restrictedMeasure (fun _ω => (m : ENNReal)) :=
              lintegral_mono_ae Y_bounded_on_A
        _ < (⊤ : ENNReal) := lintegral_const_lt_top (μ := restrictedMeasure) (ENNReal.natCast_ne_top m)

    have Y_le_X_on_A : Y ≤ᵐ[restrictedMeasure] X := by
      filter_upwards [ae_restrict_mem hA] with ω hω
      exact hω.1

    have equal_integrals_on_A :
        lintegral restrictedMeasure Y = lintegral restrictedMeasure X := by
      change (∫⁻ ω in A, Y ω ∂μ) = ∫⁻ ω in A, X ω ∂μ
      exact (weak_integral_equality A hA).symm

    have equal_ae_on_A : Y =ᵐ[restrictedMeasure] X :=
      (lintegral_eq_iff_ae_eq_of_ae_le integral_Y_ne_top
        (measurable_X.aemeasurable.restrict) Y_le_X_on_A).mp equal_integrals_on_A

    exact (ae_restrict_iff' hA).1 equal_ae_on_A.symm

  have equal_on_every_truncation :
      ∀ᵐ ω ∂μ, ∀ m : ℕ, ω ∈ event m → X ω = Y ω :=
    ae_all_iff.2 equality_on_each_event

  filter_upwards [equal_on_every_truncation] with ω hω
  by_cases hXY : X ω ≤ Y ω
  · exact hXY
  · have hYX : Y ω ≤ X ω := le_of_not_ge hXY
    by_cases hYtop : Y ω = (⊤ : ENNReal)
    · have hXtop : X ω = (⊤ : ENNReal) := top_unique (hYtop ▸ hYX)
      simp [hXtop, hYtop]
    · obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hYtop
      have hmem : ω ∈ event m := ⟨hYX, hm.le⟩
      exact (hω m hmem).le

/-- Equality of integrals against every event indicator implies equality almost
everywhere for positive random variables, using the truncation proof in the
source. The second inequality is obtained by applying the same argument with
`X` and `Y` exchanged, as required to conclude equality. -/
theorem positive_weak_integral_equality_implies_ae_equality
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ENNReal)
    (measurable_X : Measurable X)
    (measurable_Y : Measurable Y)
    (weak_integral_equality :
      ∀ A : Set Ω, MeasurableSet A →
        (∫⁻ ω in A, X ω ∂μ) = ∫⁻ ω in A, Y ω ∂μ) :
    X =ᵐ[μ] Y := by
  have X_le_Y := positive_weak_equality_implies_ae_le μ X Y measurable_X measurable_Y
    weak_integral_equality
  have Y_le_X := positive_weak_equality_implies_ae_le μ Y X measurable_Y measurable_X
    (fun A hA => (weak_integral_equality A hA).symm)
  filter_upwards [X_le_Y, Y_le_X] with ω hXY hYX
  exact le_antisymm hXY hYX

end ProSto.Conditioning
