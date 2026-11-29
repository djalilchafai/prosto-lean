import ProSto.Gaussian.WickSquarefreeCoefficient

/-!
# Original-input coefficient stage of the source Wick proof

Source: `ch-gaussiennes.tex:wick`, second proof. This is the coefficient
identity before regrouping ordered pairs into unordered pairings, not a
claim that the source pairing theorem is already complete.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

/-- The source's actual mixed moment, computed by the covariance polynomial.
The remaining pairing enumeration is a separate combinatorial stage. -/
theorem wick_source_squarefree_coefficient_identity
    {Ω d : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ d) (hX : Measurable X)
    (hGaussian : GaussianScalarTests (P.map X))
    (hcenter : (∫ ω, X ω ∂P) = 0) (n : ℕ)
    (f : Fin (2 * n) → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)) :
    ((2 * n).factorial : ℝ) * (∫ ω, ∏ i : Fin (2 * n), f i (X ω) ∂P) =
      (Nat.doubleFactorial (2 * n - 1) : ℝ) *
        (wickSecondMomentPolynomial P X
          (fun i => (f i).toContinuousLinearMap) ^ n).coeff
            (wickSquarefreeExponent (2 * n)) := by
  have hg : HasGaussianLaw X P := ⟨hX.aemeasurable,
    gaussianScalarTests_isGaussian hGaussian⟩
  have hp := wickMomentPolynomial_even_identity X hg hcenter
    (fun i => (f i).toContinuousLinearMap) n
  have he := congrArg (fun p : MvPolynomial (Fin (2 * n)) ℝ => p.coeff (wickSquarefreeExponent (2 * n))) hp
  rw [wickMomentPolynomial_squarefree_coeff, MvPolynomial.coeff_C_mul] at he
  exact he

/-- All finite products in the original theorem are integrable. -/
theorem wick_source_linearForm_products_integrable
    {Ω d ι : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ d) (hX : Measurable X)
    (hGaussian : GaussianScalarTests (P.map X))
    (s : Finset ι) (f : ι → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)) :
    Integrable (fun ω => ∏ i ∈ s, f i (X ω)) P :=
  wick_linearForm_product_integrable
    ⟨hX.aemeasurable, gaussianScalarTests_isGaussian hGaussian⟩ s
      (fun i => (f i).toContinuousLinearMap)

/-- The original odd linear-form moment assertion, with no nondegeneracy input. -/
theorem wick_source_odd_linearForm_product
    {Ω d ι : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ d) (hX : Measurable X)
    (hGaussian : GaussianScalarTests (P.map X))
    (hcenter : (∫ ω, X ω ∂P) = 0)
    (s : Finset ι) (hodd : Odd s.card)
    (f : ι → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)) :
    (∫ ω, ∏ i ∈ s, f i (X ω) ∂P) = 0 :=
  wick_odd_linearForm_product X hX
    ⟨hX.aemeasurable, gaussianScalarTests_isGaussian hGaussian⟩ hcenter s hodd
      (fun i => (f i).toContinuousLinearMap)

end ProSto.Gaussian
