import ProSto.Conditioning.SourceDominatedReferenceGenericKernel
import ProSto.Conditioning.SourceDominatedReferenceDensityIndependence
import ProSto.Conditioning.ConditionalKernelUniqueness

/-! Independence criterion for conditional kernels of arbitrary
product-density laws, using an explicit countable generating π-system for the
coordinate whose conditional law is considered. -/

open MeasureTheory Set
open ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace ProSto.Conditioning

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A product-density law is a product of its marginals exactly when its
normalized conditional-row kernel is almost everywhere the constant first
marginal kernel. The countable generating π-system hypothesis is explicit,
so this applies in particular to finite-dimensional Borel spaces. -/
theorem sourceDominatedReferenceGeneric_independence_iff_kernel_eq_marginal_ae
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((μ.prod ν).withDensity f)]
    (x₀ : α) (C : Set (Set α)) [Countable C]
    (hGen : ‹MeasurableSpace α› = MeasurableSpace.generateFrom C)
    (hPi : IsPiSystem C) :
    Measure.map Prod.swap ((μ.prod ν).withDensity f) =
        (ν.withDensity (sourceDominatedReferenceSecondMarginal μ f)).prod
          (Measure.map Prod.fst ((μ.prod ν).withDensity f)) ↔
      ∀ᵐ y ∂ν.withDensity (sourceDominatedReferenceSecondMarginal μ f),
        sourceDominatedReferenceGenericMarkovKernel μ f hf x₀ y =
          Kernel.const β (Measure.map Prod.fst ((μ.prod ν).withDensity f)) y := by
  let ρ := (μ.prod ν).withDensity f
  let νY := ν.withDensity (sourceDominatedReferenceSecondMarginal μ f)
  let νX := Measure.map Prod.fst ρ
  let K := sourceDominatedReferenceGenericMarkovKernel μ f hf x₀
  let KX : Kernel β α := Kernel.const β νX
  have hνY : IsProbabilityMeasure νY := by
    dsimp [νY]
    exact sourceDominatedReferenceMarginal_isProbabilityMeasure μ ν f hf
  have hνX : IsProbabilityMeasure νX := by
    dsimp [νX, ρ]
    infer_instance
  letI : IsProbabilityMeasure νY := hνY
  letI : IsProbabilityMeasure νX := hνX
  have hK : IsMarkovKernel K :=
    sourceDominatedReferenceGenericMarkovKernel_isMarkovKernel μ f hf x₀
  have hKX : IsMarkovKernel KX := by
    dsimp [KX]
    infer_instance
  letI : IsMarkovKernel K := hK
  letI : IsMarkovKernel KX := hKX
  letI : IsFiniteKernel K :=
    sourceDominatedReferenceGenericMarkovKernel_isFiniteKernel μ f hf x₀
  have hComp : Measure.map Prod.swap ρ = νY ⊗ₘ K := by
    simpa [ρ, νY, K] using
      sourceDominatedReferenceGeneric_swappedLaw_eq_compProd μ ν f hf x₀
  have hConst : νY ⊗ₘ KX = νY.prod νX := by
    simpa [KX] using (Measure.compProd_const (μ := νY) (ν := νX))
  constructor
  · intro hIndependent
    have hKernelComp : νY ⊗ₘ K = νY ⊗ₘ KX := by
      calc
        νY ⊗ₘ K = Measure.map Prod.swap ρ := hComp.symm
        _ = νY.prod νX := by simpa [ρ, νY, νX] using hIndependent
        _ = νY ⊗ₘ KX := hConst.symm
    have hRect : ∀ ⦃A : Set α⦄, MeasurableSet A →
        ∀ ⦃B : Set β⦄, MeasurableSet B →
          (∫⁻ y in B, K y A ∂νY) = ∫⁻ y in B, KX y A ∂νY := by
      intro A hA B hB
      calc
        (∫⁻ y in B, K y A ∂νY) = (νY ⊗ₘ K) (B ×ˢ A) :=
          (Measure.compProd_apply_prod hB hA).symm
        _ = (νY ⊗ₘ KX) (B ×ˢ A) := by rw [hKernelComp]
        _ = ∫⁻ y in B, KX y A ∂νY := Measure.compProd_apply_prod hB hA
    exact conditionalProbabilityKernel_unique_ae νY K KX C hGen hPi hRect
  · intro hKernelAE
    have hKernelComp : νY ⊗ₘ K = νY ⊗ₘ KX :=
      Measure.compProd_congr hKernelAE
    calc
      Measure.map Prod.swap ρ = νY ⊗ₘ K := hComp
      _ = νY ⊗ₘ KX := hKernelComp
      _ = νY.prod νX := hConst

end ProSto.Conditioning
