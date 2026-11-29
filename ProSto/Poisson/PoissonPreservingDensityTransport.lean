import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.Jacobian

/-! The determinant-one density-transport step in source `stato` (i).
This is a direct change of variables through an actual measure-preserving
measurable equivalence, with the inverse substitution displayed. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poisson_preserving_map_withDensity
    {A : Type*} [MeasurableSpace A] (μ : Measure A) (e : A ≃ᵐ A)
    (he : MeasurePreserving e μ μ) (f : A → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e = μ.withDensity (fun y => f (e.symm y)) := by
  ext S hS
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (hS.preimage e.measurable),
    withDensity_apply _ hS]
  rw [← lintegral_indicator (hS.preimage e.measurable), ← lintegral_indicator hS]
  have hG : Measurable (S.indicator (fun y => f (e.symm y))) :=
    (hf.comp e.symm.measurable).indicator hS
  calc
    (∫⁻ x, (e ⁻¹' S).indicator f x ∂μ) =
        ∫⁻ x, S.indicator (fun y => f (e.symm y)) (e x) ∂μ := by
      apply lintegral_congr
      intro x
      by_cases hx : e x ∈ S <;> simp [Set.indicator, hx]
    _ = ∫⁻ y, S.indicator (fun y => f (e.symm y)) y ∂μ := he.lintegral_comp hG

end ProSto.Poisson
