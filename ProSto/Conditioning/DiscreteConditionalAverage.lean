import Mathlib

/-!
# The single-atom calculation in the discrete construction

Source: `ch-conditionnement.tex`, construction of conditional expectation for
a discrete sub-σ-algebra, lines 261--279 (in particular the verification on
the test variable `Z = 1_{B_n}`).

The source's calculation on one positive-probability atom is isolated here:
the average of an integrable variable over that atom, multiplied by its
indicator, has the same integral over the atom as the original variable.
This is only the single-atom calculation. It does not formalize the countable
sum defining the conditional expectation or its measurability and global
approximation property.
-/

namespace ProSto.Conditioning

open MeasureTheory

/-- On a measurable atom of positive probability, integrating the atomwise
average against the atom indicator recovers the integral of the original
variable over that atom. This is the calculation in the source proof for
`Z = 1_{B_n}`. -/
theorem discrete_conditional_average_integral_on_atom
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (B : Set Ω) (hB : MeasurableSet B)
    (hBpos : 0 < μ.real B) (_hX : IntegrableOn X B μ) :
    ∫ ω in B,
        ((∫ x in B, X x ∂μ) / μ.real B) *
          Set.indicator B (fun _ : Ω => (1 : ℝ)) ω ∂μ =
      ∫ ω in B, X ω ∂μ := by
  have h_indicator : ∀ᵐ ω ∂μ, ω ∈ B →
      ((∫ x in B, X x ∂μ) / μ.real B) *
          Set.indicator B (fun _ : Ω => (1 : ℝ)) ω =
        (∫ x in B, X x ∂μ) / μ.real B := by
    filter_upwards [] with ω hω
    simp [Set.indicator_of_mem hω]
  rw [setIntegral_congr_ae hB h_indicator]
  rw [setIntegral_const, smul_eq_mul]
  field_simp [ne_of_gt hBpos]

end ProSto.Conditioning
