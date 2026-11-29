import ProSto.Conditioning.ConditionalLawSourceTheorem

/-! Source occurrence `ch-conditionnement.tex:claim-955-156` and the product
integral identity in claim-972-158. Conditional-law factorization gives the
source product-test formula by integrating first against the conditional
kernel and then against the observation law. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Filter

namespace ProSto.Conditioning

/-- The first marginal of the conditional-law disintegration, in source order
`(Y,X)`, recovers the law of `X`; hence this marginal is determined by the
law of `Y` and the conditional kernel. -/
theorem source_conditionalLaw_first_marginal
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    (P : Measure Ω) (X : Ω → E) (Y : Ω → F)
    (hX : Measurable X) (hY : Measurable Y)
    (K : Kernel F E) [IsMarkovKernel K]
    (hJoint : P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K) :
    ((P.map Y) ⊗ₘ K).map Prod.snd = P.map X := by
  rw [← hJoint, Measure.map_map measurable_snd (hY.prodMk hX)]
  rfl

/-- Positive measurable product tests satisfy the disintegration formula
whenever the joint law factors through the conditional kernel. -/
theorem source_conditionalLaw_positive_product_test
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F)
    (K : Kernel F E) [IsMarkovKernel K]
    (hJoint : P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K)
    (φ : E → ℝ≥0∞) (hφ : Measurable φ)
    (ψ : F → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ p, φ p.2 * ψ p.1 ∂P.map (fun ω => (Y ω, X ω)) =
      ∫⁻ y, (∫⁻ x, φ x ∂K y) * ψ y ∂P.map Y := by
  have hIntegrand : Measurable (fun p : F × E => ψ p.1 * φ p.2) :=
    hψ.comp measurable_fst |>.mul (hφ.comp measurable_snd)
  calc
    ∫⁻ p, φ p.2 * ψ p.1 ∂P.map (fun ω => (Y ω, X ω)) =
        ∫⁻ p, ψ p.1 * φ p.2 ∂((P.map Y) ⊗ₘ K) := by
          rw [hJoint]
          congr 1
          ext p
          exact mul_comm _ _
    _ = ∫⁻ y, (∫⁻ x, ψ y * φ x ∂K y) ∂P.map Y :=
      Measure.lintegral_compProd hIntegrand
    _ = ∫⁻ y, (∫⁻ x, φ x ∂K y) * ψ y ∂P.map Y := by
      congr 1
      funext y
      rw [lintegral_const_mul (ψ y) hφ]
      rw [mul_comm]


/-- Bounded measurable real product tests satisfy the source disintegration
identity. Boundedness supplies integrability both on the joint law and on each
conditional probability fiber. -/
theorem source_conditionalLaw_bounded_real_product_test
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F)
    (K : Kernel F E) [IsMarkovKernel K]
    (hJoint : P.map (fun ω => (Y ω, X ω)) = (P.map Y) ⊗ₘ K)
    (φ : E → ℝ) (hφ : Measurable φ) (Cφ : ℝ)
    (hφBound : ∀ x, ‖φ x‖ ≤ Cφ)
    (ψ : F → ℝ) (hψ : Measurable ψ) (Cψ : ℝ) (hCψ : 0 ≤ Cψ)
    (hψBound : ∀ y, ‖ψ y‖ ≤ Cψ) :
    ∫ p, φ p.2 * ψ p.1 ∂P.map (fun ω => (Y ω, X ω)) =
      ∫ y, (∫ x, φ x ∂K y) * ψ y ∂P.map Y := by
  have hIntegrand : Measurable (fun p : F × E => ψ p.1 * φ p.2) :=
    hψ.comp measurable_fst |>.mul (hφ.comp measurable_snd)
  have hBound : ∀ p : F × E, ‖ψ p.1 * φ p.2‖ ≤ Cψ * Cφ := by
    intro p
    calc
      ‖ψ p.1 * φ p.2‖ = ‖ψ p.1‖ * ‖φ p.2‖ := norm_mul _ _
      _ ≤ Cψ * Cφ := mul_le_mul (hψBound p.1) (hφBound p.2) (norm_nonneg _) hCψ
  have hInt : Integrable (fun p : F × E => ψ p.1 * φ p.2)
      ((P.map Y) ⊗ₘ K) :=
    Integrable.of_bound hIntegrand.stronglyMeasurable.aestronglyMeasurable
      (Cψ * Cφ) (Eventually.of_forall hBound)
  have hφInt : ∀ y, Integrable φ (K y) := by
    intro y
    exact Integrable.of_bound hφ.stronglyMeasurable.aestronglyMeasurable Cφ
      (Eventually.of_forall hφBound)
  calc
    ∫ p, φ p.2 * ψ p.1 ∂P.map (fun ω => (Y ω, X ω)) =
        ∫ p, ψ p.1 * φ p.2 ∂((P.map Y) ⊗ₘ K) := by
          rw [hJoint]
          congr 1
          ext p
          exact mul_comm _ _
    _ = ∫ y, (∫ x, ψ y * φ x ∂K y) ∂P.map Y :=
      Measure.integral_compProd hInt
    _ = ∫ y, (∫ x, φ x ∂K y) * ψ y ∂P.map Y := by
      congr 1
      funext y
      rw [integral_const_mul (ψ y) φ, mul_comm]

end ProSto.Conditioning
