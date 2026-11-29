import ProSto.Brownian.WienerSourceCylinderProbabilities
import ProSto.Brownian.WienerSourceRectangleUniqueness

/-! Existence and uniqueness for the literal real heat-kernel rectangle
specification, with only strictly positive ordered times as in the source. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def SourceWienerRectangleSpecification (d : ℕ) (μ : Measure (SourceWienerPath d)) : Prop :=
  ∀ n : ℕ, 0<n → ∀ u : Fin n → ℝ≥0, StrictMono u → (∀ i, 0<u i) →
    ∀ D : Fin n → Set (Fin d → ℝ), (∀ i, MeasurableSet (D i)) →
      μ.real {w | ∀ i, w (u i)∈D i}=
        ∫ x in Set.univ.pi D, sourceWienerCylinderPDFReal u x ∂volume

theorem sourceWienerMeasure_specification (d : ℕ) :
    SourceWienerRectangleSpecification d (sourceWienerMeasure d) := by
  intro n _ u hu hp D hD
  exact sourceBrownian_heat_cylinder_probability (sourceWienerMeasure d) (sourceWienerFiltration d)
    (sourceWienerEvaluation d) (sourceWiener_canonical_Brownian d) u hu hp D hD

theorem sourceWienerMeasure_unique (d : ℕ) (μ : Measure (SourceWienerPath d)) [IsProbabilityMeasure μ]
    (hμ : SourceWienerRectangleSpecification d μ) : μ=sourceWienerMeasure d := by
  apply sourceWiener_measure_ext_strict_rectangles
  intro n hn u hu hp D hD
  have hr := (hμ n hn u hu hp D hD).trans ((sourceWienerMeasure_specification d) n hn u hu hp D hD).symm
  have he := congrArg ENNReal.ofReal hr
  change ENNReal.ofReal (μ {w | ∀ i, w (u i)∈D i}).toReal=
    ENNReal.ofReal ((sourceWienerMeasure d) {w | ∀ i, w (u i)∈D i}).toReal at he
  rwa [ENNReal.ofReal_toReal (measure_ne_top μ _),ENNReal.ofReal_toReal (measure_ne_top (sourceWienerMeasure d) _)] at he

theorem sourceWienerMeasure_exists_unique (d : ℕ) :
    ∃! μ : Measure (SourceWienerPath d), IsProbabilityMeasure μ ∧ SourceWienerRectangleSpecification d μ := by
  refine ⟨sourceWienerMeasure d,⟨inferInstance,sourceWienerMeasure_specification d⟩,?_⟩
  rintro μ ⟨hprob,hμ⟩
  letI := hprob
  exact sourceWienerMeasure_unique d μ hμ

end ProSto.Brownian
