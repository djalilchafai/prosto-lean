import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Source occurrence `ch-conditionnement.tex:claim-908-151`, lines 908–940.
Every Polish space, with its Borel sigma algebra, is a standard Borel space. -/

namespace ProSto.Conditioning

/-- A Polish topological space equipped with its Borel measurable space is
standard Borel. -/
theorem source_polishSpace_standardBorel
    (E : Type*) [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] [PolishSpace E] :
    StandardBorelSpace E := by
  infer_instance

end ProSto.Conditioning
