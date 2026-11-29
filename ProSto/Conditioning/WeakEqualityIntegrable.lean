import Mathlib

/-!
# Weak equality of integrable random variables

Source: `ch-conditionnement.tex`, Lemma `egalitefaible`, proof lines 120–126.

This module formalizes only the integrable case. The source proof chooses
`A = {X ≥ Y}` and then `A = {X ≤ Y}`. On each set it uses the positive part
of the corresponding signed difference, whose integral is zero, to obtain
the two almost-everywhere inequalities. The source only sketches the positive
possibly non-integrable case; it is not included here.
-/

namespace ProSto.Conditioning

open MeasureTheory

/-- In the integrable case, equality of integrals against every event indicator
forces equality almost everywhere.

This is the integrable subcase of `ch-conditionnement.tex`, Lemma
`egalitefaible`. The `weak_integral_equality` hypothesis is the source's
condition `E(X 1_A) = E(Y 1_A)` translated into set integrals. -/
theorem weak_integral_equality_implies_ae_equality
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ)
    (measurable_X : Measurable X)
    (measurable_Y : Measurable Y)
    (integrable_X : Integrable X μ)
    (integrable_Y : Integrable Y μ)
    (weak_integral_equality :
      ∀ A : Set Ω, MeasurableSet A →
        (∫ ω in A, X ω ∂μ) = ∫ ω in A, Y ω ∂μ) :
    X =ᵐ[μ] Y := by
  let difference : Ω → ℝ := fun ω => X ω - Y ω
  have integrable_difference : Integrable difference μ := by
    dsimp [difference]
    exact integrable_X.sub integrable_Y

  let upper_event : Set Ω := {ω | Y ω ≤ X ω}
  have measurable_upper_event : MeasurableSet upper_event := by
    exact measurableSet_le measurable_Y measurable_X

  have integral_difference_on_upper_event :
      (∫ ω in upper_event, difference ω ∂μ) = 0 := by
    rw [show difference = fun ω => X ω - Y ω by rfl, integral_sub
      integrable_X.integrableOn integrable_Y.integrableOn]
    rw [weak_integral_equality upper_event measurable_upper_event]
    simp

  /- On `{X ≥ Y}`, the positive part of `X - Y` is the difference itself;
     outside this event, the positive part is zero. Thus its integral equals
     the integral of the difference over the event chosen in the source proof. -/
  have positive_part_integral_zero :
      (∫ ω, (Real.toNNReal (difference ω) : ℝ) ∂μ) = 0 := by
    have positive_part_is_indicator :
        (fun ω => (Real.toNNReal (difference ω) : ℝ)) =
          Set.indicator upper_event difference := by
      funext ω
      by_cases hω : ω ∈ upper_event
      · have h_nonnegative : 0 ≤ difference ω := by
          dsimp [upper_event, difference] at hω ⊢
          linarith
        simp [Set.indicator_of_mem hω, Real.coe_toNNReal', h_nonnegative]
      · have h_negative : difference ω ≤ 0 := by
          dsimp [upper_event, difference] at hω ⊢
          linarith
        simp [Set.indicator_of_notMem hω, Real.toNNReal_eq_zero.mpr h_negative]
    rw [positive_part_is_indicator, integral_indicator measurable_upper_event,
      integral_difference_on_upper_event]

  have positive_part_zero_ae :
      (fun ω => (Real.toNNReal (difference ω) : ℝ)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => (Real.toNNReal (difference ω)).2)
      integrable_difference.real_toNNReal).mp positive_part_integral_zero

  have difference_nonpositive_ae : difference ≤ᵐ[μ] 0 := by
    filter_upwards [positive_part_zero_ae] with ω hω
    have h_toNNReal : Real.toNNReal (difference ω) = 0 :=
      NNReal.coe_eq_zero.mp hω
    exact (Real.toNNReal_eq_zero.mp h_toNNReal)

  let lower_event : Set Ω := {ω | X ω ≤ Y ω}
  have measurable_lower_event : MeasurableSet lower_event := by
    exact measurableSet_le measurable_X measurable_Y

  have integral_neg_difference_on_lower_event :
      (∫ ω in lower_event, -difference ω ∂μ) = 0 := by
    rw [show (fun ω => -difference ω) = fun ω => Y ω - X ω by
      funext ω
      dsimp [difference]
      ring,
      integral_sub integrable_Y.integrableOn integrable_X.integrableOn]
    rw [weak_integral_equality lower_event measurable_lower_event]
    simp

  /- The second event `{X ≤ Y}` makes `Y - X` nonnegative; this is the
     negative-part step in the source proof. -/
  have negative_part_integral_zero :
      (∫ ω, (Real.toNNReal (-difference ω) : ℝ) ∂μ) = 0 := by
    have negative_part_is_indicator :
        (fun ω => (Real.toNNReal (-difference ω) : ℝ)) =
          Set.indicator lower_event (fun ω => -difference ω) := by
      funext ω
      by_cases hω : ω ∈ lower_event
      · have h_nonnegative : 0 ≤ -difference ω := by
          dsimp [lower_event, difference] at hω ⊢
          linarith
        simp [Set.indicator_of_mem hω, Real.coe_toNNReal', h_nonnegative]
      · have h_nonpositive : -difference ω ≤ 0 := by
          dsimp [lower_event, difference] at hω ⊢
          linarith
        simp [Set.indicator_of_notMem hω,
          Real.toNNReal_eq_zero.mpr h_nonpositive]
    rw [negative_part_is_indicator, integral_indicator measurable_lower_event,
      integral_neg_difference_on_lower_event]

  have negative_part_zero_ae :
      (fun ω => (Real.toNNReal (-difference ω) : ℝ)) =ᵐ[μ] 0 := by
    have integrable_neg_difference : Integrable (fun ω => -difference ω) μ :=
      integrable_difference.neg
    exact (integral_eq_zero_iff_of_nonneg
      (fun ω => (Real.toNNReal (-difference ω)).2)
      integrable_neg_difference.real_toNNReal).mp negative_part_integral_zero

  have difference_nonnegative_ae : 0 ≤ᵐ[μ] difference := by
    filter_upwards [negative_part_zero_ae] with ω hω
    have h_toNNReal : Real.toNNReal (-difference ω) = 0 :=
      NNReal.coe_eq_zero.mp hω
    have h_nonpositive : -difference ω ≤ 0 := Real.toNNReal_eq_zero.mp h_toNNReal
    linarith

  have difference_zero_ae : difference =ᵐ[μ] 0 := by
    filter_upwards [difference_nonpositive_ae, difference_nonnegative_ae] with ω hle hge
    linarith
  filter_upwards [difference_zero_ae] with ω hω
  dsimp [difference] at hω ⊢
  linarith

end ProSto.Conditioning
