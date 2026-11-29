import ProSto.Conditioning.SourceDominatedReferenceRowKernel
import ProSto.Conditioning.ConditionalKernelRectangleDisintegration
import ProSto.Conditioning.ConditionalKernelUniqueness

/-! Source occurrence `ch-conditionnement.tex:claim-869-141`, lines 878–879.
Independence of the two coordinates is equivalent to the conditional law of
the first coordinate being its marginal law almost everywhere under the law of
the second coordinate. -/

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory
open ProbabilityTheory

namespace ProSto.Conditioning

/-- Independence, stated as a product law, is equivalent to equality of the
conditional probability kernel with the first marginal almost everywhere.
This measure-valued formulation is the precise kernel form of equality of
conditional and marginal densities. -/
theorem sourceDominatedReference_independence_iff_kernel_eq_marginal_ae
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)] :
    Measure.map Prod.swap ((volume.prod volume).withDensity f) =
        (volume.withDensity (sourceDominatedReferenceSecondMarginal volume f)).prod
          (Measure.map Prod.fst ((volume.prod volume).withDensity f)) ↔
      ∀ᵐ y ∂volume.withDensity (sourceDominatedReferenceSecondMarginal volume f),
        sourceDominatedReferenceMarkovKernel f hf y =
          Kernel.const ℝ (Measure.map Prod.fst ((volume.prod volume).withDensity f)) y := by
  let ρ := (volume.prod volume).withDensity f
  let νY := volume.withDensity (sourceDominatedReferenceSecondMarginal volume f)
  let νX := Measure.map Prod.fst ρ
  let K := sourceDominatedReferenceMarkovKernel f hf
  let KX : Kernel ℝ ℝ := Kernel.const ℝ νX
  have hνY : IsProbabilityMeasure νY :=
    sourceDominatedReferenceMarginal_isProbabilityMeasure volume volume f hf
  have hνX : IsProbabilityMeasure νX := by
    dsimp [νX, ρ]
    infer_instance
  letI : IsProbabilityMeasure νY := hνY
  letI : IsProbabilityMeasure νX := hνX
  have hK : IsMarkovKernel K := sourceDominatedReferenceMarkovKernel_isMarkovKernel f hf
  have hKX : IsMarkovKernel KX := by
    dsimp [KX]
    infer_instance
  letI : IsMarkovKernel K := hK
  letI : IsMarkovKernel KX := hKX
  letI : IsFiniteKernel K := sourceDominatedReferenceMarkovKernel_isFiniteKernel f hf
  letI : Countable rationalIicPiSystem := by
    unfold rationalIicPiSystem
    exact Set.countable_iUnion (fun r : ℚ => Set.countable_singleton (Set.Iic (r : ℝ)))
  have hComp : Measure.map Prod.swap ρ = νY ⊗ₘ K := by
    simpa [ρ, νY, K] using sourceDominatedReference_swappedLaw_eq_compProd f hf
  have hConst : νY ⊗ₘ KX = νY.prod νX := by
    simpa [KX] using (Measure.compProd_const (μ := νY) (ν := νX))
  constructor
  · intro hIndependent
    have hKernelComp : νY ⊗ₘ K = νY ⊗ₘ KX := by
      calc
        νY ⊗ₘ K = Measure.map Prod.swap ρ := hComp.symm
        _ = νY.prod νX := by simpa [ρ, νY, νX] using hIndependent
        _ = νY ⊗ₘ KX := hConst.symm
    have hRect : ∀ ⦃A : Set ℝ⦄, MeasurableSet A →
        ∀ ⦃B : Set ℝ⦄, MeasurableSet B →
          (∫⁻ y in B, K y A ∂νY) = ∫⁻ y in B, KX y A ∂νY := by
      intro A hA B hB
      calc
        (∫⁻ y in B, K y A ∂νY) = (νY ⊗ₘ K) (B ×ˢ A) :=
          (Measure.compProd_apply_prod hB hA).symm
        _ = (νY ⊗ₘ KX) (B ×ˢ A) := by rw [hKernelComp]
        _ = ∫⁻ y in B, KX y A ∂νY := Measure.compProd_apply_prod hB hA
    exact conditionalProbabilityKernel_unique_ae νY K KX
      rationalIicPiSystem rationalIicPiSystem_generatesBorel
      rationalIicPiSystem_isPiSystem hRect
  · intro hKernelAE
    have hKernelComp : νY ⊗ₘ K = νY ⊗ₘ KX := Measure.compProd_congr hKernelAE
    calc
      Measure.map Prod.swap ρ = νY ⊗ₘ K := hComp
      _ = νY ⊗ₘ KX := hKernelComp
      _ = νY.prod νX := hConst

end ProSto.Conditioning
