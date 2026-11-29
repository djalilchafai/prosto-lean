import ProSto.Gaussian.WickMomentPolynomial
import Mathlib.Data.Fintype.Perm

/-!
# Squarefree coefficient on the moment side of the source Wick proof

Source: `ch-gaussiennes.tex:wick`, second proof. A squarefree term in the
expanded moment visits each label once, hence is indexed by a permutation.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

/-- The exponent vector of the product of all formal weights once. -/
def wickSquarefreeExponent (m : ℕ) : Fin m →₀ ℕ :=
  ∑ i : Fin m, Finsupp.single i 1

private theorem wick_exponent_eq_iff_bijective (m : ℕ) (j : Fin m → Fin m) :
    (∑ k : Fin m, Finsupp.single (j k) 1) = wickSquarefreeExponent m ↔
      Function.Bijective j := by
  classical
  constructor
  · intro he
    apply Function.Surjective.bijective_of_finite
    intro i
    by_contra h
    have hmiss : ∀ k, j k ≠ i := by simpa using h
    have hh := congrArg (fun d : Fin m →₀ ℕ => d i) he
    simp [wickSquarefreeExponent, Finsupp.single_apply, hmiss] at hh
  · intro hj
    exact (Equiv.ofBijective j hj).sum_comp (fun i => Finsupp.single i 1)

/-- Squarefree coefficients select exactly the bijective label assignments. -/
theorem wick_product_X_squarefree_coeff (m : ℕ) (j : Fin m → Fin m) :
    (∏ k : Fin m, (MvPolynomial.X (j k) : MvPolynomial (Fin m) ℝ)).coeff
      (wickSquarefreeExponent m) = if Function.Bijective j then 1 else 0 := by
  classical
  have hp : (∏ k : Fin m, (MvPolynomial.X (j k) : MvPolynomial (Fin m) ℝ)) =
      MvPolynomial.monomial (∑ k : Fin m, Finsupp.single (j k) 1) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    rfl
  simp only [hp, MvPolynomial.coeff_monomial, wick_exponent_eq_iff_bijective]

/-- The exact factorial coefficient multiplying the actual product moment. -/
theorem wickMomentPolynomial_squarefree_coeff
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (X : Ω → E) (m : ℕ) (L : Fin m → E →L[ℝ] ℝ) :
    (wickMomentPolynomial P X L m).coeff (wickSquarefreeExponent m) =
      (m.factorial : ℝ) * (∫ ω, ∏ i : Fin m, L i (X ω) ∂P) := by
  classical
  simp only [wickMomentPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    wick_product_X_squarefree_coeff]
  have he (j : Fin m → Fin m) :
      (∫ ω, ∏ k : Fin m, L (j k) (X ω) ∂P) *
          (if Function.Bijective j then (1 : ℝ) else 0) =
      if Function.Bijective j then (∫ ω, ∏ i : Fin m, L i (X ω) ∂P) else 0 := by
    by_cases hj : Function.Bijective j
    · simp only [hj, ↓reduceIte, mul_one]
      congr 1
      funext ω
      exact (Equiv.ofBijective j hj).prod_comp (fun i => L i (X ω))
    · simp only [hj, ↓reduceIte, mul_zero]
  simp_rw [he]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [← Fintype.card_subtype (fun j : Fin m → Fin m => Function.Bijective j)]
  have hc : Fintype.card {j : Fin m → Fin m // Function.Bijective j} = m.factorial := by
    rw [Fintype.card_congr (Equiv.bijectiveEquiv), Fintype.card_perm, Fintype.card_fin]
  rw [hc]

end ProSto.Gaussian
