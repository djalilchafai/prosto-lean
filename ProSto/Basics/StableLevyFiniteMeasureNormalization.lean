import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic

/-! Positive scalar factors cancel from the actual finite-measure
normalization, including the zero-measure convention. This will identify
the rescaled jump intensity's marks with actual conditional original-law
marks; index zero is not assigned a positive scalar. -/
open MeasureTheory
open scoped NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_finite_measure_normalize_smul {Ω : Type*} [Nonempty Ω] [MeasurableSpace Ω]
    (μ : FiniteMeasure Ω) (c : ℝ≥0) (hc : c ≠ 0) : (c • μ).normalize = μ.normalize := by
  by_cases hμ : μ = 0
  · subst μ
    rw [smul_zero]
  have hm : (c • μ).mass = c*μ.mass := by rw [FiniteMeasure.mass,FiniteMeasure.smul_apply];rfl
  have hmμ : μ.mass ≠ 0 := (FiniteMeasure.mass_nonzero_iff μ).mpr hμ
  have hsm : c • μ ≠ 0 := (FiniteMeasure.mass_nonzero_iff _).mp (by rw [hm];exact mul_ne_zero hc hmμ)
  apply ProbabilityMeasure.eq_of_forall_apply_eq
  intro s hs
  rw [FiniteMeasure.normalize_eq_of_nonzero _ hsm s,FiniteMeasure.normalize_eq_of_nonzero _ hμ s,
    hm,FiniteMeasure.smul_apply,smul_eq_mul,mul_inv_rev]
  calc
    (μ.mass)⁻¹*c⁻¹*(c*μ s) = (μ.mass)⁻¹*(c⁻¹*c)*μ s := by ring
    _ = (μ.mass)⁻¹*μ s := by rw [inv_mul_cancel₀ hc,MulOneClass.mul_one]

end ProSto.Basics
