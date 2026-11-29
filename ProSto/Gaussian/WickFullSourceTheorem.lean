import ProSto.Gaussian.WickSourceCoefficientIdentity
import ProSto.Gaussian.WickPairingWeightFibers
import ProSto.Gaussian.WickPairingCardinality

/-!
# Full original-source Wick theorem

Source: `ch-gaussiennes.tex:wick`, the coefficient-comparison proof.
Original Gaussian scalar tests and actual centering give all integrability,
all even linear-form moments, odd-product vanishing and the cardinality of
genuine unordered pairings. No moment recursion or pairing contract is input.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

/-- The complete even-product formula from the original source hypotheses. -/
theorem wick_source_even_linearForm_product
    {Ω d : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ d) (hX : Measurable X)
    (hGaussian : GaussianScalarTests (P.map X))
    (hcenter : (∫ ω, X ω ∂P) = 0) (n : ℕ)
    (f : Fin (2*n) → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)) :
    (∫ ω, ∏ i : Fin (2*n), f i (X ω) ∂P) =
      ∑ A : WickPairing (2*n),
        wickPairingWeight A (fun i j => ∫ ω, f i (X ω) * f j (X ω) ∂P) := by
  classical
  let C : Fin (2*n) → Fin (2*n) → ℝ :=
    fun i j => ∫ ω, f i (X ω) * f j (X ω) ∂P
  have hs : ∀ i j, C i j = C j i := by
    intro i j
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun _ => mul_comm _ _)
  have hc := wick_source_squarefree_coefficient_identity P X hX hGaussian hcenter n f
  have hq : wickSecondMomentPolynomial P X (fun i => (f i).toContinuousLinearMap) =
      wickCovariancePolynomial C := rfl
  rw [hq, wickCovariancePolynomial_squarefree_pairings n C hs] at hc
  have hf : ((2*n).factorial : ℝ) =
      (Nat.doubleFactorial (2*n-1) : ℝ) * (n.factorial * 2^n : ℕ) := by
    exact_mod_cast (wickPairing_card n ▸ wickPairing_ordered_labeling_card n)
  rw [← mul_assoc, ← hf] at hc
  exact (mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (2*n))) hc

/-- Full source theorem with all moment orders, the odd assertion and the
actual unordered-pairing count. This includes n=0 and dimension zero. -/
theorem wick_full_source_theorem
    {Ω d : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ d) (hX : Measurable X)
    (hGaussian : GaussianScalarTests (P.map X))
    (hcenter : (∫ ω, X ω ∂P) = 0) :
    (∀ m (f : Fin m → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)),
      Integrable (fun ω => ∏ i : Fin m, f i (X ω)) P) ∧
    (∀ n (f : Fin (2*n) → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)),
      (∫ ω, ∏ i : Fin (2*n), f i (X ω) ∂P) =
        ∑ A : WickPairing (2*n),
          wickPairingWeight A (fun i j => ∫ ω, f i (X ω) * f j (X ω) ∂P)) ∧
    (∀ n (f : Fin (2*n+1) → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)),
      (∫ ω, ∏ i : Fin (2*n+1), f i (X ω) ∂P) = 0) ∧
    (∀ n, Fintype.card (WickPairing (2*n)) = Nat.doubleFactorial (2*n-1)) := by
  refine ⟨?_, ?_, ?_, wickPairing_card⟩
  · intro m f
    exact wick_source_linearForm_products_integrable P X hX hGaussian Finset.univ f
  · exact wick_source_even_linearForm_product P X hX hGaussian hcenter
  · intro n f
    exact wick_source_odd_linearForm_product P X hX hGaussian hcenter Finset.univ
      (by simp only [Finset.card_univ, Fintype.card_fin]; exact ⟨n, by omega⟩) f

end ProSto.Gaussian
