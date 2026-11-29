import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.Jacobian

/-! Measure-preserving change of coordinates between two ambient spaces.
This is the elementary density substitution used when separating the last arrival. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poisson_density_change_of_coordinates
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) (e : A ≃ᵐ B)
    (he : MeasurePreserving e μ ν) (f : A → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e = ν.withDensity (fun y => f (e.symm y)) := by
  ext S hS
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (hS.preimage e.measurable),
    withDensity_apply _ hS, ← lintegral_indicator (hS.preimage e.measurable),
    ← lintegral_indicator hS]
  have hG : Measurable (S.indicator (fun y => f (e.symm y))) :=
    (hf.comp e.symm.measurable).indicator hS
  calc
    (∫⁻ x, (e ⁻¹' S).indicator f x ∂μ) =
        ∫⁻ x, S.indicator (fun y => f (e.symm y)) (e x) ∂μ := by
      apply lintegral_congr
      intro x
      by_cases hx : e x ∈ S <;> simp [Set.indicator, hx]
    _ = ∫⁻ y, S.indicator (fun y => f (e.symm y)) y ∂ν := he.lintegral_comp hG

end ProSto.Poisson
