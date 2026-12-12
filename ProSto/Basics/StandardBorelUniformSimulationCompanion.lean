import ProSto.Basics.UniformFairBitsSimulationSource
import Mathlib.Probability.Kernel.Representation

/-! Labelled domain companion to the simulation problem ch-rappels:69–75.
Standard Borel targets admit actual measurable uniform/bit simulators.
The source poses the problem on arbitrary measurable targets: this companion
neither asserts that general existence nor algorithmic complexity optimality. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Basics

def uniformUnitProjection (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem uniformUnitProjection_measurable : Measurable uniformUnitProjection := by
  unfold uniformUnitProjection
  fun_prop

theorem uniformUnitProjection_coe (x : unitInterval) :
    uniformUnitProjection x = x := by
  apply Subtype.ext
  simp [uniformUnitProjection, min_eq_right x.property.2, max_eq_right x.property.1]

theorem uniformUnitProjection_has_law :
    HasLaw uniformUnitProjection (volume : Measure unitInterval) uniformUnitLaw := by
  refine ⟨uniformUnitProjection_measurable.aemeasurable, ?_⟩
  have hcoe : (volume : Measure unitInterval).map Subtype.val = uniformUnitLaw := by
    simpa [uniformUnitLaw] using unitInterval.measurePreserving_subtypeVal.map_eq
  rw [← hcoe, Measure.map_map uniformUnitProjection_measurable measurable_subtypeVal]
  have h : uniformUnitProjection ∘ (Subtype.val : unitInterval → ℝ) = id := by
    funext x
    exact uniformUnitProjection_coe x
  rw [h, Measure.map_id]

theorem standardBorel_uniform_simulation_companion
    {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] : UniformSimulable μ := by
  let : Nonempty E := nonempty_of_isProbabilityMeasure μ
  obtain ⟨f, hf, hmap⟩ := μ.exists_measurable_map_eq
  have hlaw : HasLaw f μ (volume : Measure unitInterval) := ⟨hf.aemeasurable,hmap⟩
  exact ⟨f ∘ uniformUnitProjection,hf.comp uniformUnitProjection_measurable,
    hlaw.comp uniformUnitProjection_has_law⟩

theorem standardBorel_fair_bits_simulation_companion
    {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] : FairBitSimulable μ :=
  (uniform_fair_bits_closed_representation_equivalence μ).mp
    (standardBorel_uniform_simulation_companion μ)

theorem standardBorel_original_uniform_simulation_companion
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    (P : Measure Ω) (U : Ω → ℝ) (hU : HasLaw U uniformUnitLaw P)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    ∃ f : ℝ → E, Measurable f ∧ HasLaw (f ∘ U) μ P := by
  obtain ⟨f,hf,hlaw⟩ := standardBorel_uniform_simulation_companion μ
  exact ⟨f,hf,hlaw.comp hU⟩

end ProSto.Basics
