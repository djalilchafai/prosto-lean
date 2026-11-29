import ProSto.Brownian.SourceFilteredBrownian
import Mathlib.Probability.Kernel.CondDistrib

/-! Conditional averaging for a genuinely independent Gaussian increment.
This helper has primitive joint independence and an actual increment law;
the source companions derive those inputs from the French definition. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem source_independent_increment_conditional_average
    {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → H} {D : Ω → Fin d → ℝ}
    (hX : Measurable X) (hD : Measurable D) (hi : IndepFun X D P)
    (v : ℝ≥0) (hl : HasLaw D (sourceBrownianGaussian d v) P)
    (e : H → Fin d → ℝ) (he : Measurable e)
    (f : (Fin d → ℝ) → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) :
    P[(fun ω => f (e (X ω)+D ω)) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω => ∫ z, f (e (X ω)+z) ∂sourceBrownianGaussian d v := by
  have : IsProbabilityMeasure (sourceBrownianGaussian d v) := by
    unfold sourceBrownianGaussian
    infer_instance
  have hk := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := P) hX hD
    (κ := Kernel.const H (sourceBrownianGaussian d v)) (by
      rw [Measure.compProd_const,← hl.map_eq]
      exact hi.map_prod_eq_prod_map_map hX.aemeasurable hD.aemeasurable)
  have hk' := ae_of_ae_map hX.aemeasurable hk
  have hi' : Integrable (fun ω => f (e (X ω)+D ω)) P := by
    apply Integrable.mono' (integrable_const C)
    · exact (hf.comp ((he.comp hX).add hD)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ω => hb _
  have hc := condExp_prod_ae_eq_integral_condDistrib hX hD.aemeasurable
    (f := fun p : H × (Fin d → ℝ) => f (e p.1+p.2))
    (hf.comp ((he.comp measurable_fst).add measurable_snd)).stronglyMeasurable hi'
  filter_upwards [hc,hk'] with ω hω hkω
  rw [hω]
  change (∫ z, f (e (X ω)+z) ∂condDistrib D X P (X ω)) = _
  rw [hkω]
  rfl

end ProSto.Brownian
