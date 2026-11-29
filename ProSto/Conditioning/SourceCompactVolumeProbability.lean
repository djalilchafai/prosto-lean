import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Source-bounded component of `ch-conditionnement.tex:claim-991-163`.
Any supplied finite, nonzero volume measure can be normalized to a probability
law, with the expected scaling formula. This isolates the normalization step;
it does not construct Riemannian volume or prove compactness makes that volume
finite. -/

open MeasureTheory Set

namespace ProSto.Conditioning

/-- Normalize a supplied finite volume measure into a probability law. -/
noncomputable def sourceNormalizedFiniteVolumeLaw {X : Type*}
    [MeasurableSpace X] [Nonempty X] (μ : FiniteMeasure X) : ProbabilityMeasure X :=
  μ.normalize

theorem sourceNormalizedFiniteVolumeLaw_apply {X : Type*}
    [MeasurableSpace X] [Nonempty X] (μ : FiniteMeasure X) (hμ : μ ≠ 0)
    (A : Set X) :
    sourceNormalizedFiniteVolumeLaw μ A = μ.mass⁻¹ * μ A := by
  exact μ.normalize_eq_of_nonzero hμ A

theorem sourceNormalizedFiniteVolumeLaw_totalMass {X : Type*}
    [MeasurableSpace X] [Nonempty X] (μ : FiniteMeasure X) :
    (sourceNormalizedFiniteVolumeLaw μ : Measure X) Set.univ = 1 := by
  exact IsProbabilityMeasure.measure_univ

theorem sourceCompactSpace_volume_isFinite {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] : IsFiniteMeasure μ := by
  rw [isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace]
  infer_instance

/-- A finite-on-compacts measure on a compact space can be normalized after
the compactness theorem supplies global finiteness. -/
noncomputable def sourceNormalizedCompactVolumeLaw {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X] [Nonempty X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] : ProbabilityMeasure X :=
  sourceNormalizedFiniteVolumeLaw ⟨μ, sourceCompactSpace_volume_isFinite μ⟩

theorem sourceNormalizedCompactVolumeLaw_totalMass {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X] [Nonempty X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    (sourceNormalizedCompactVolumeLaw μ : Measure X) Set.univ = 1 := by
  exact IsProbabilityMeasure.measure_univ

end ProSto.Conditioning
