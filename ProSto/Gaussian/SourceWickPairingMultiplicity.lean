import ProSto.Gaussian.SourceWickOrderedCoefficient
import ProSto.Gaussian.WickPairingWeightFibers
import ProSto.Gaussian.WickPairingCardinality

/-! Orientations, orderings and cancellation in the second Wick proof,
French lines 653–664. -/

open MeasureTheory
namespace ProSto.Gaussian

/-- A genuine pairing has two independent endpoint orders per pair and all
permutations of its n blocks. -/
theorem wick_source_orientation_and_order_counts (n : ℕ) (A : WickPairing (2 * n)) :
    Fintype.card ((b : A.val.parts) → (Fin 2 ≃ b.val)) = 2 ^ n ∧
    Fintype.card (Fin n ≃ A.val.parts) = n.factorial := by
  classical
  have hc : Fintype.card A.val.parts = n := by simpa using wickPairing_card_parts n A
  let h (b : A.val.parts) : Fin 2 ≃ b.val :=
    Fintype.equivOfCardEq (by simpa using (A.prop b.val b.prop).symm)
  let e : Fin n ≃ A.val.parts := Fintype.equivOfCardEq (by simp [hc])
  constructor
  · rw [Fintype.card_pi]
    simp_rw [Fintype.card_equiv (h _)]
    simp [wickPairing_card_parts n A]
  · rw [Fintype.card_equiv e, Fintype.card_fin]

/-- For the actual coordinate pair expectations each unordered weight occurs
2^n n! times. Substituting this count in the ordered coefficient identity
cancels the factorial and gives the printed mixed moment. -/
theorem wick_source_coordinate_pairing_multiplicity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (X : Ω → EuclideanSpace ℝ (Fin (2 * n))) (hm : Measurable X)
    (hg : GaussianScalarTests (P.map X)) (hc : (∫ ω, X ω ∂P) = 0) :
    let C := fun i j => ∫ ω, X ω i * X ω j ∂P
    (∑ e : (Fin n × Fin 2) ≃ Fin (2 * n), ∏ r : Fin n, C (e (r, 0)) (e (r, 1))) =
      ((2 ^ n * n.factorial : ℕ) : ℝ) * ∑ A : WickPairing (2 * n), wickPairingWeight A C ∧
    (∫ ω, ∏ i, X ω i ∂P) = ∑ A : WickPairing (2 * n), wickPairingWeight A C := by
  intro C
  have hs (u v : Fin (2 * n)) : C u v = C v u := by simp [C, mul_comm]
  have factor := wickCovariancePolynomial_squarefree_pairings n C hs
  rw [wickCovariancePolynomial_squarefree_ordered] at factor
  refine ⟨by simpa only [wickOrderedPairWeight, Nat.mul_comm (2 ^ n) n.factorial] using factor, ?_⟩
  have h := wick_ordered_coordinate_coefficient P n X hm hg hc
  change ((2 * n).factorial : ℝ) * (∫ ω, ∏ i, X ω i ∂P) =
    (Nat.doubleFactorial (2 * n - 1) : ℝ) * ∑ e : (Fin n × Fin 2) ≃ Fin (2 * n), wickOrderedPairWeight n C e at h
  have count : ((2 * n).factorial : ℝ) =
      (Nat.doubleFactorial (2 * n - 1) : ℝ) * (n.factorial * 2 ^ n : ℕ) := by
    exact_mod_cast (wickPairing_card n ▸ wickPairing_ordered_labeling_card n)
  rw [factor, ← mul_assoc, ← count] at h
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (2 * n)) h

end ProSto.Gaussian
