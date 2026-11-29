import ProSto.Conditioning.ConditionalKernelBoundedTestsToDisintegration

/-! Literal original-space conditional-law characterization, ch-conditionnement.tex
924–945. The existing rational-CDF/Radon–Nikodym construction supplies the shared
kernel. Uniqueness here is among kernels satisfying the source conditional-test
identities, with joint factorization derived rather than assumed. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem conditionalLaw_test_characterization_source_theorem
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y) :
    ∃ K : Kernel F E, IsMarkovKernel K ∧
      (P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K) ∧
      (∀ K' : Kernel F E, IsMarkovKernel K' →
        (∀ φ : E → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
          P[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
            fun ω => ∫ x, φ x ∂K' (Y ω)) →
        ∀ᵐ y ∂P.map Y, K y = K' y) ∧
      (∀ K' : Kernel F E, IsMarkovKernel K' →
        (∀ φ : E → ℝ≥0∞, Measurable φ →
          P⁻[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
            fun ω => ∫⁻ x, φ x ∂K' (Y ω)) →
        ∀ᵐ y ∂P.map Y, K y = K' y) ∧
      (∀ φ : E → ℝ≥0∞, Measurable φ →
        P⁻[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
          fun ω => ∫⁻ x, φ x ∂K (Y ω)) ∧
      (∀ φ : E → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
        P[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
          fun ω => ∫ x, φ x ∂K (Y ω)) ∧
      (∀ (n : ℕ) (φ : E → EuclideanSpace ℝ (Fin n)), StronglyMeasurable φ →
        Integrable (fun ω => φ (X ω)) P →
        (∀ᵐ y ∂P.map Y, Integrable φ (K y)) ∧
          P[(fun ω => φ (X ω)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
            fun ω => ∫ x, φ x ∂K (Y ω)) := by
  obtain ⟨K, hK, hj, hu, hp, hb, hv⟩ := conditionalLaw_source_theorem P X Y hX hY
  refine ⟨K, hK, hj, ?_, ?_, hp, hb, hv⟩
  · intro K' hK' ht
    let : IsMarkovKernel K' := hK'
    exact hu K' hK' (conditionalKernel_joint_of_bounded_real_tests P X Y hX hY K' ht)
  · intro K' hK' ht
    let : IsMarkovKernel K' := hK'
    exact hu K' hK' (conditionalKernel_joint_of_positive_tests P X Y hX hY K' ht)

end ProSto.Conditioning
