import ProSto.Basics.SourceEuclideanBorelPiSystem
import ProSto.Conditioning.SourceVectorDensityIndependence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Finite-dimensional specialization for ch-conditionnement.tex:881–884,
claim-881-142. Supply the countable generating pi-system internally, rather
than leaving its existence as a caller premise. Both dimensions may be zero.
The final endpoint uses the actual Euclidean Lebesgue reference measures.
The generic density-independence module is imported unchanged. -/
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Conditioning

theorem sourceEuclideanReference_independence_iff_conditionalDensity_eq_marginal_ae
    (p q : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin p)))
    (ν : Measure (EuclideanSpace ℝ (Fin q))) [SigmaFinite μ] [SFinite ν]
    (f : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞)
    (hf : Measurable f) [IsProbabilityMeasure ((μ.prod ν).withDensity f)] :
    Measure.map Prod.swap ((μ.prod ν).withDensity f) =
        (ν.withDensity (sourceDominatedReferenceSecondMarginal μ f)).prod
          (Measure.map Prod.fst ((μ.prod ν).withDensity f)) ↔
      ∀ᵐ y ∂ν.withDensity (sourceDominatedReferenceSecondMarginal μ f),
        ∀ᵐ x ∂μ,
          sourceDominatedReferenceConditionalRowDensity μ f x y =
            sourceDominatedReferenceGenericFirstMarginal ν f x := by
  have hs := ProSto.Basics.sourceEuclideanBorelPiSystem_spec p
  letI : Countable (ProSto.Basics.sourceEuclideanBorelPiSystem p) := hs.1.to_subtype
  exact sourceDominatedReferenceGeneric_independence_iff_conditionalDensity_eq_marginal_ae
    μ ν f hf 0 (ProSto.Basics.sourceEuclideanBorelPiSystem p) hs.2.1 hs.2.2

/-- The printed finite-dimensional Lebesgue-density independence criterion,
with no supplied generator, pi-system, or exceptional-fiber hypothesis. -/
theorem sourceEuclideanLebesgue_independence_iff_conditionalDensity_eq_marginal_ae
    (p q : ℕ)
    (f : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞)
    (hf : Measurable f)
    [IsProbabilityMeasure (((volume : Measure (EuclideanSpace ℝ (Fin p))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin q)))).withDensity f)] :
    Measure.map Prod.swap (((volume : Measure (EuclideanSpace ℝ (Fin p))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin q)))).withDensity f) =
        ((volume : Measure (EuclideanSpace ℝ (Fin q))).withDensity
          (sourceDominatedReferenceSecondMarginal volume f)).prod
          (Measure.map Prod.fst (((volume : Measure (EuclideanSpace ℝ (Fin p))).prod
            (volume : Measure (EuclideanSpace ℝ (Fin q)))).withDensity f)) ↔
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin q))).withDensity
        (sourceDominatedReferenceSecondMarginal volume f),
        ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin p))),
          sourceDominatedReferenceConditionalRowDensity volume f x y =
            sourceDominatedReferenceGenericFirstMarginal volume f x := by
  exact sourceEuclideanReference_independence_iff_conditionalDensity_eq_marginal_ae
    p q volume volume f hf

end ProSto.Conditioning
