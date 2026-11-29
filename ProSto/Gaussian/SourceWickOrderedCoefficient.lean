import ProSto.Gaussian.WickSourceCoefficientIdentity
import ProSto.Gaussian.WickCovariancePolynomialExpansion

/-! Squarefree coefficient comparison in the second Wick proof,
French lines 646–653. -/

open MeasureTheory
namespace ProSto.Gaussian

/-- Extracting the coefficient of the product of all the weights equates the
factorial times the original coordinate moment with the double factorial
times the sum over ordered sequences of ordered pairs covering every label. -/
theorem wick_ordered_coordinate_coefficient {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (X : Ω → EuclideanSpace ℝ (Fin (2 * n))) (hm : Measurable X)
    (hg : GaussianScalarTests (P.map X)) (hc : (∫ ω, X ω ∂P) = 0) :
    ((2 * n).factorial : ℝ) * (∫ ω, ∏ i, X ω i ∂P) =
      (Nat.doubleFactorial (2 * n - 1) : ℝ) *
        ∑ e : (Fin n × Fin 2) ≃ Fin (2 * n),
          ∏ r : Fin n, ∫ ω, X ω (e (r, 0)) * X ω (e (r, 1)) ∂P := by
  let C (i j : Fin (2 * n)) := ∫ ω, X ω i * X ω j ∂P
  have h := wick_source_squarefree_coefficient_identity P X hm hg hc n
    (fun i => (EuclideanSpace.proj i).toLinearMap)
  change ((2 * n).factorial : ℝ) * (∫ ω, ∏ i, X ω i ∂P) =
    (Nat.doubleFactorial (2 * n - 1) : ℝ) *
      (wickCovariancePolynomial C ^ n).coeff (wickSquarefreeExponent (2 * n)) at h
  rw [wickCovariancePolynomial_squarefree_ordered] at h
  exact h

end ProSto.Gaussian
