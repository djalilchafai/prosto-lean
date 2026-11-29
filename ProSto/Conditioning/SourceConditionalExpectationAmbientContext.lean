import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Exact formal context for `ch-conditionnement.tex:claim-406-89`,
lines 406–408. The random variables share one original probability space;
the two named sigma algebras are arbitrary sub-sigma-algebras of its ambient
sigma algebra. No inclusion, independence, or countable-generation relation
between them is assumed here. -/

namespace ProSto.Conditioning
open MeasureTheory

/-- The common original probability-space context used by the conditional
expectation chapter. -/
structure SourceConditionalExpectationAmbientContext where
  Ω : Type*
  ambient : MeasurableSpace Ω
  P : Measure Ω
  probability : IsProbabilityMeasure P
  B : MeasurableSpace Ω
  G : MeasurableSpace Ω
  B_le_ambient : B ≤ ambient
  G_le_ambient : G ≤ ambient

end ProSto.Conditioning
