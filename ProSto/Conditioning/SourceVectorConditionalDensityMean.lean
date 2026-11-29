import ProSto.Conditioning.SourceDominatedReferenceGenericKernel
import ProSto.Conditioning.ConditionalKernelOriginalSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Bridge a product-density disintegration to the vector conditional mean
on the original probability space. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- A product-density conditional kernel represents the original-space
conditional expectation of a finite-dimensional vector. The marginal-law
identity is explicit, so the result can be used with any reference measures
for which the joint density model is available. -/
theorem source_vector_conditionalDensity_mean
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p q : ℕ)
    (X : Ω → EuclideanSpace ℝ (Fin p))
    (Y : Ω → EuclideanSpace ℝ (Fin q))
    (hX : Measurable X) (hY : Measurable Y)
    (hXInt : Integrable X P)
    (μ : Measure (EuclideanSpace ℝ (Fin p)))
    (ν : Measure (EuclideanSpace ℝ (Fin q)))
    [SFinite μ] [SFinite ν]
    (f : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞)
    (hf : Measurable f)
    [IsProbabilityMeasure ((μ.prod ν).withDensity f)]
    (x₀ : EuclideanSpace ℝ (Fin p))
    (hDensity : P.map (fun ω => (Y ω, X ω)) =
      Measure.map Prod.swap ((μ.prod ν).withDensity f)) :
    P[(fun ω => X ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω => ∫ x, x ∂sourceDominatedReferenceGenericMarkovKernel μ f hf x₀ (Y ω) := by
  let K := sourceDominatedReferenceGenericMarkovKernel μ f hf x₀
  have hMarginal : P.map Y =
      ν.withDensity (sourceDominatedReferenceSecondMarginal μ f) := by
    calc
      P.map Y = (P.map (fun ω => (Y ω, X ω))).map Prod.fst := by
        rw [Measure.map_map measurable_fst (hY.prodMk hX)]
        rfl
      _ = (Measure.map Prod.swap ((μ.prod ν).withDensity f)).map Prod.fst :=
        congrArg (fun ρ => ρ.map Prod.fst) hDensity
      _ = ((μ.prod ν).withDensity f).map Prod.snd := by
        rw [Measure.map_map measurable_fst measurable_swap]
        rfl
      _ = ν.withDensity (sourceDominatedReferenceSecondMarginal μ f) :=
        sourceDominatedReference_map_snd_eq_withDensity_marginal μ ν f hf
  have hJoint : P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K := by
    calc
      P.map (fun ω => (Y ω, X ω)) =
          Measure.map Prod.swap ((μ.prod ν).withDensity f) := hDensity
      _ = (ν.withDensity (sourceDominatedReferenceSecondMarginal μ f)) ⊗ₘ K :=
        sourceDominatedReferenceGeneric_swappedLaw_eq_compProd μ ν f hf x₀
      _ = (P.map Y) ⊗ₘ K := by rw [hMarginal]
  have hK : IsMarkovKernel K :=
    sourceDominatedReferenceGenericMarkovKernel_isMarkovKernel μ f hf x₀
  letI : IsMarkovKernel K := hK
  exact (conditionalKernel_original_integrable_mean P X Y hX hY K hJoint
    (fun x => x) stronglyMeasurable_id hXInt).2

end ProSto.Conditioning
