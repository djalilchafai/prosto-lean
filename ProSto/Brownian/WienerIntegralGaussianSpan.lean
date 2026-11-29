import ProSto.Brownian.WienerIntegralStepEvaluation

/-! The completed actual step integral is onto exactly the original closed
Brownian L² span G. Surjectivity is proved from closed range and the actual
images of time indicators; G is not supplied as an assumed integral range. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)

def sourceWienerGaussianSpan : Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ (Set.range (sourceWienerBrownianLp P B hB))).topologicalClosure

theorem sourceWienerIntegral_mem_gaussianSpan (f : SourceWienerHilbert) :
    sourceWienerIntegral P B hB f ∈ sourceWienerGaussianSpan P B hB := by
  refine sourceWienerStepIntegrand_dense.induction ?_
    ((Submodule.isClosed_topologicalClosure _).preimage (sourceWienerIntegral P B hB).continuous) f
  intro x hx
  obtain ⟨a,rfl⟩ := hx
  rw [sourceWienerIntegral_step]
  change (Finsupp.linearCombination ℝ (sourceWienerBrownianLp P B hB) a) ∈ sourceWienerGaussianSpan P B hB
  rw [Finsupp.linearCombination_apply]
  apply Submodule.sum_mem
  intro t ht
  apply Submodule.smul_mem
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t,rfl⟩)

theorem sourceWienerIntegral_range :
    (sourceWienerIntegral P B hB).toLinearMap.range = sourceWienerGaussianSpan P B hB := by
  apply le_antisymm
  · rintro y ⟨f,rfl⟩
    exact sourceWienerIntegral_mem_gaussianSpan P B hB f
  · apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro y ⟨t,rfl⟩
      exact ⟨sourceWienerTimeVector t,sourceWienerIntegral_time P B hB t⟩
    · exact (sourceWienerIntegral P B hB).isometry.isClosedEmbedding.isClosed_range

def sourceWienerIntegralToGaussianSpan : SourceWienerHilbert →ₗᵢ[ℝ] sourceWienerGaussianSpan P B hB where
  toLinearMap := (sourceWienerIntegral P B hB).toLinearMap.codRestrict _ (sourceWienerIntegral_mem_gaussianSpan P B hB)
  norm_map' := (sourceWienerIntegral P B hB).norm_map

theorem sourceWienerIntegralToGaussianSpan_surjective : Function.Surjective (sourceWienerIntegralToGaussianSpan P B hB) := by
  intro g
  have hg : g.val ∈ (sourceWienerIntegral P B hB).toLinearMap.range := by
    rw [sourceWienerIntegral_range]
    exact g.prop
  obtain ⟨f,hf⟩ := hg
  exact ⟨f,Subtype.ext hf⟩

def sourceWienerIntegralEquiv : SourceWienerHilbert ≃ₗᵢ[ℝ] sourceWienerGaussianSpan P B hB :=
  LinearIsometryEquiv.ofSurjective (sourceWienerIntegralToGaussianSpan P B hB)
    (sourceWienerIntegralToGaussianSpan_surjective P B hB)

end ProSto.Brownian
