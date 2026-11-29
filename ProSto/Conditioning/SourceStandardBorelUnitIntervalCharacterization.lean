import ProSto.Conditioning.SourceStandardBorelUnitIntervalCoding

/-!
# The source standard-Borel characterization in both directions

Source: `ch-conditionnement.tex:claim-908-150`, lines 908–940, specifically
the definition in lines 911–913.

The frozen coding module proves that a Mathlib standard-Borel space has a
measurable isomorphism with a Borel subset of `[0,1]`. This repair adds the
converse and exports the equivalence with the source definition.

For the converse, a Borel subset of the unit interval admits a compatible
Polish topology. We pull that topology back through the given measurable
equivalence. The pulled topology is Polish, and its Borel sigma algebra is
exactly the original measurable space on `E`. The subset is not assumed
closed, and its inherited subspace topology is not assumed complete.
-/

open MeasureTheory Set

namespace ProSto.Conditioning

/-- A measurable isomorphism with a Borel subset of `[0,1]` supplies a
compatible Polish topology on the original measurable space. No standard-
Borel or topological assumption on `E` is made. -/
theorem source_standardBorel_of_measurableEquiv_borelSubset_unitInterval
    (E : Type*) [MeasurableSpace E]
    (D : Set (Set.Icc (0 : ℝ) 1)) (hD : MeasurableSet D) (e : E ≃ᵐ D) :
    StandardBorelSpace E := by
  have hDStandard : StandardBorelSpace D := hD.standardBorel
  obtain ⟨t, hBorel, hPolish⟩ := hDStandard.polish
  let : TopologicalSpace D := t
  let : BorelSpace D := hBorel
  let : PolishSpace D := hPolish
  let : TopologicalSpace E := TopologicalSpace.induced e t
  have : PolishSpace E := e.toEquiv.polishSpace_induced
  have : BorelSpace E := e.measurableEmbedding.borelSpace ⟨rfl⟩
  infer_instance

/-- Exact source characterization: a measurable space is standard Borel
if and only if it is measurably isomorphic to a Borel subset of `[0,1]`. -/
theorem source_standardBorel_iff_measurableEquiv_borelSubset_unitInterval
    (E : Type*) [MeasurableSpace E] :
    StandardBorelSpace E ↔
      ∃ D : Set (Set.Icc (0 : ℝ) 1), MeasurableSet D ∧ Nonempty (E ≃ᵐ D) := by
  constructor
  · intro hE
    let : StandardBorelSpace E := hE
    exact source_standardBorel_measurableEquiv_borelSubset_unitInterval E
  · rintro ⟨D, hD, ⟨e⟩⟩
    exact source_standardBorel_of_measurableEquiv_borelSubset_unitInterval E D hD e

end ProSto.Conditioning
