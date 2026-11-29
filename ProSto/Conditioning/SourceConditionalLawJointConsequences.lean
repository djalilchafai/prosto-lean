import ProSto.Conditioning.SourceConditionalLawProductTestDisintegration
import ProSto.Conditioning.SourceConditionalLawIndependence

/-! Source occurrences `ch-conditionnement.tex:claim-955-156`,
`claim-955-157`, and `claim-972-158`, lines 955–978. This packages the
consequences of a conditional-law disintegration using one and the same
source-constructed kernel. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- The conditional law determines the joint law's product tests and
characterizes independence by being almost everywhere equal to the
unconditional law of the first coordinate. -/
theorem source_conditionalLaw_joint_consequences
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y) :
    ∃ K : Kernel F E, IsMarkovKernel K ∧
      P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K ∧
      (∀ (φ : E → ℝ≥0∞) (hφ : Measurable φ)
        (ψ : F → ℝ≥0∞) (hψ : Measurable ψ),
        ∫⁻ p, φ p.2 * ψ p.1 ∂P.map (fun ω => (Y ω, X ω)) =
          ∫⁻ y, (∫⁻ x, φ x ∂K y) * ψ y ∂P.map Y) ∧
      (∀ (φ : E → ℝ) (hφ : Measurable φ) (Cφ : ℝ)
        (hφBound : ∀ x, ‖φ x‖ ≤ Cφ)
        (ψ : F → ℝ) (hψ : Measurable ψ) (Cψ : ℝ) (hCψ : 0 ≤ Cψ)
        (hψBound : ∀ y, ‖ψ y‖ ≤ Cψ),
        ∫ p, φ p.2 * ψ p.1 ∂P.map (fun ω => (Y ω, X ω)) =
          ∫ y, (∫ x, φ x ∂K y) * ψ y ∂P.map Y) ∧
      (IndepFun X Y P ↔
        K =ᵐ[P.map Y] Kernel.const F (P.map X)) := by
  obtain ⟨K, hK, hJoint, _, _, _, _⟩ :=
    conditionalLaw_source_theorem P X Y hX hY
  refine ⟨K, hK, hJoint, ?_, ?_, ?_⟩
  · intro φ hφ ψ hψ
    exact source_conditionalLaw_positive_product_test P X Y K hJoint φ hφ ψ hψ
  · intro φ hφ Cφ hφBound ψ hψ Cψ hCψ hψBound
    exact source_conditionalLaw_bounded_real_product_test P X Y K hJoint
      φ hφ Cφ hφBound ψ hψ Cψ hCψ hψBound
  · exact source_conditionalLaw_independence_iff_kernel_eq_marginal
      P X Y hX hY K hJoint

end ProSto.Conditioning
