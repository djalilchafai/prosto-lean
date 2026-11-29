import ProSto.Brownian.BrownianMeasureCompletion

/-! Exact transport back from an auxiliary completion for genuinely raw
measurable functions. This does not identify raw filtrations or arbitrary
nonmeasurable representatives.
-/

open MeasureTheory ProSto.Brownian

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_completion_map {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (P : Measure Ω) (f : Ω → V) (hm : Measurable f) :
    P.completion.map (fun ω : NullMeasurableSpace Ω P => f ω) = P.map f := by
  have hmc : @Measurable (NullMeasurableSpace Ω P) V inferInstance inferInstance
      (fun ω => f ω) := fun A hA => (hm hA).nullMeasurableSet
  ext A hA
  rw [Measure.map_apply hmc hA, Measure.map_apply hm hA]
  rfl

theorem iidRealLIL_completion_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ) (hm : Measurable f) :
    Integrable f P.completion ↔ Integrable f P := by
  have hmc : @Measurable (NullMeasurableSpace Ω P) ℝ inferInstance inferInstance
      (fun ω => f ω) := fun A hA => (hm hA).nullMeasurableSet
  have h1 := integrable_map_measure (μ := P.completion) (f := fun ω : NullMeasurableSpace Ω P => f ω)
    (g := id) aestronglyMeasurable_id hmc.aemeasurable
  have h2 := integrable_map_measure (μ := P) (f := f) (g := id)
    aestronglyMeasurable_id hm.aemeasurable
  simp only [Function.comp_def, id_eq] at h1 h2
  rw [iidRealLIL_completion_map P f hm] at h1
  exact h1.symm.trans h2

theorem iidRealLIL_completion_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ) (hm : Measurable f) :
    (∫ ω, f ω ∂P.completion) = ∫ ω, f ω ∂P := by
  have hmc : @Measurable (NullMeasurableSpace Ω P) ℝ inferInstance inferInstance
      (fun ω => f ω) := fun A hA => (hm hA).nullMeasurableSet
  have h1 := integral_map (μ := P.completion) (f := id) hmc.aemeasurable aestronglyMeasurable_id
  have h2 := integral_map (μ := P) (f := id) hm.aemeasurable aestronglyMeasurable_id
  simp only [Function.comp_def, id_eq] at h1 h2
  rw [iidRealLIL_completion_map P f hm] at h1
  exact h1.symm.trans h2

end ProSto.Basics
