import ProSto.Poisson.OrderStatisticsUniformCoordinateSplit
import Mathlib.MeasureTheory.Integral.Prod

/-! Fubini formulas for actual finite vectors, split into contiguous blocks
or into a first coordinate and its remaining coordinates. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

@[simp] theorem orderStatisticsUniformCoordinateSplit_append {a b : ℕ}
    (u : Fin a → ℝ) (v : Fin b → ℝ) :
    orderStatisticsUniformCoordinateSplit a b (Fin.append u v) = (u,v) := by
  ext i
  · simp
  · simp

@[simp] theorem orderStatisticsUniformCoordinateSplit_symm {a b : ℕ}
    (p : (Fin a → ℝ) × (Fin b → ℝ)) :
    (orderStatisticsUniformCoordinateSplit a b).symm p = Fin.append p.1 p.2 := by
  apply (orderStatisticsUniformCoordinateSplit a b).injective
  simp

theorem orderStatisticsUniform_lintegral_append (a b : ℕ)
    (f : (Fin (a+b) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, f w ∂volume) = ∫⁻ u, ∫⁻ v, f (Fin.append u v) ∂volume ∂volume := by
  let e := orderStatisticsUniformCoordinateSplit a b
  have he : MeasurePreserving e.symm volume volume :=
    (orderStatisticsUniformCoordinateSplit_preserves_volume a b).symm
  rw [← he.lintegral_comp hf]
  change (∫⁻ p, f (e.symm p) ∂((volume : Measure (Fin a → ℝ)).prod (volume : Measure (Fin b → ℝ)))) = _
  simpa only [Function.comp_def, e, orderStatisticsUniformCoordinateSplit_symm] using
    (lintegral_prod (μ := volume) (ν := volume) (f ∘ e.symm)
      (hf.comp e.symm.measurable).aemeasurable)

theorem orderStatisticsUniform_lintegral_cons (b : ℕ)
    (f : (Fin (b+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, f w ∂volume) = ∫⁻ x : ℝ, ∫⁻ v, f (Fin.cons x v) ∂volume ∂volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (b+1) => ℝ) 0
  have he : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (b+1) => ℝ) 0).symm
  have heq (p : ℝ × (Fin b → ℝ)) : e.symm p = Fin.cons p.1 p.2 := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [e, MeasurableEquiv.piFinSuccAbove_apply]
    · simp [e, MeasurableEquiv.piFinSuccAbove_apply]
  rw [← he.lintegral_comp hf]
  change (∫⁻ p, f (e.symm p) ∂((volume : Measure ℝ).prod (volume : Measure (Fin b → ℝ)))) = _
  simpa only [Function.comp_def, heq] using
    (lintegral_prod (μ := volume) (ν := volume) (f ∘ e.symm)
      (hf.comp e.symm.measurable).aemeasurable)

end ProSto.Poisson
