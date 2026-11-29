import ProSto.Poisson.PoissonCountArrivalDensityCut
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The source count bracket splits the joint arrival density into an
exponential tail and constant Lebesgue density on the ordered simplex. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poisson_count_arrival_restricted_density (rate : ℝ) (hr : 0 < rate) (n : ℕ)
    (t : ℝ) (ht : 0 < t) :
    (((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))).withDensity
      (fun p => ENNReal.ofReal (if 0 < p.1 then poissonArrivalGammaDensity rate n p.1 else 0) *
        poissonUniformOrderDensity n p.1 p.2)).restrict (poissonCountArrivalCut n t) =
      ((expMeasure rate).restrict (Ioi t)).prod
        (ENNReal.ofReal (rate^n) • volume.restrict (poissonUniformSimplex n t)) := by
  classical
  have hsecond : ENNReal.ofReal (rate^n) • volume.restrict (poissonUniformSimplex n t) =
      volume.withDensity ((poissonUniformSimplex n t).indicator (fun _ => ENNReal.ofReal (rate^n))) := by
    rw [withDensity_indicator (poissonUniformSimplex_measurable n t), withDensity_const]
  have hexp : expMeasure rate = (volume : Measure ℝ).withDensity (exponentialPDF rate) := rfl
  rw [restrict_withDensity (poissonCountArrivalCut_measurable n t),
    ← withDensity_indicator (poissonCountArrivalCut_measurable n t), hsecond, hexp,
    restrict_withDensity measurableSet_Ioi, ← withDensity_indicator measurableSet_Ioi,
    prod_withDensity (f := (Ioi t).indicator (exponentialPDF rate))
      (g := (poissonUniformSimplex n t).indicator (fun _ => ENNReal.ofReal (rate^n)))
      ((ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal rate)).indicator measurableSet_Ioi)
      (measurable_const.indicator (poissonUniformSimplex_measurable n t))]
  exact withDensity_congr_ae (Filter.Eventually.of_forall fun ⟨u, w⟩ =>
    poisson_count_arrival_cut_density rate hr n t ht u w)

end ProSto.Poisson
