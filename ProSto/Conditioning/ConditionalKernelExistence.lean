import ProSto.Conditioning.ConditionalKernelConditionalExpectation
import ProSto.Conditioning.ConditionalKernelUniqueness

/-!
# Source-facing existence and uniqueness assembly for `loicond`

Source: `ch-conditionnement.tex`, proof of `loicond`, lines 1014–1162.
The course embeds the standard Borel value space into a Borel subset of `ℝ`,
constructs the real conditional law by rational Radon–Nikodym derivatives and
Stieltjes extension, repairs the exceptional set, then transports the kernel
back to the original space. The preceding modules formalize those steps in
that order. This file assembles their conclusions; the embedding, support
identity, and countable generating π-system are explicit data, as in the
source reduction and uniqueness argument.
-/

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory
open ProbabilityTheory

namespace ProSto.Conditioning

/-- The source construction in `loicond`, assembled as a probability kernel
whose composition product is the joint law pulled back from the real
representation. -/
theorem loicond_kernel_exists_on_borel_support
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    (D : Set ℝ) (hD : MeasurableSet D) (hz₀ : z₀ ∈ D)
    (h : E ≃ᵐ D)
    (hSupport : ρ ((Set.univ : Set F) ×ˢ Dᶜ) = 0) :
    ∃ K : Kernel F E, IsMarkovKernel K ∧
      jointMeasureOnSupport ρ D h = jointFirstMarginal ρ ⊗ₘ K ∧
      ∀ (φ : E → ℝ), Measurable φ → (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
        (jointMeasureOnSupport ρ D h)[
          (fun p : F × E => φ p.2) | MeasurableSpace.comap Prod.fst inferInstance]
          =ᵐ[jointMeasureOnSupport ρ D h] fun p => ∫ x, φ x ∂K p.1 := by
  refine ⟨transportedConditionalKernel ρ z₀ D hD h, ?_, ?_, ?_⟩
  · exact transportedConditionalKernel_isMarkovKernel ρ z₀ D hD hz₀ h
  · exact jointMeasureOnSupport_eq_compProd ρ z₀ D hD hz₀ h hSupport
  · intro φ hφ hBound
    exact transportedConditionalKernel_eq_condExp_bounded
      ρ z₀ D hD hz₀ h hSupport φ hφ hBound

/-- The source uniqueness conclusion appended to the existence construction.
`C` is the countable π-system generating the measurable value space, whose
existence is part of the Borel-space premise in the text. -/
theorem loicond_kernel_unique_ae
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (ν : Measure F) [IsProbabilityMeasure ν]
    (K K' : Kernel F E) [IsMarkovKernel K] [IsMarkovKernel K']
    (C : Set (Set E)) [Countable C]
    (hGen : ‹MeasurableSpace E› = MeasurableSpace.generateFrom C)
    (hPi : IsPiSystem C)
    (hRect : ∀ ⦃A : Set E⦄, MeasurableSet A →
      ∀ ⦃B : Set F⦄, MeasurableSet B →
        (∫⁻ y in B, K y A ∂ν) = ∫⁻ y in B, K' y A ∂ν) :
    ∀ᵐ y ∂ν, K y = K' y := by
  exact conditionalProbabilityKernel_unique_ae ν K K' C hGen hPi hRect

end ProSto.Conditioning
