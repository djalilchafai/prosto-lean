import ProSto.Gaussian.WickSquarefreeCoefficient
import Mathlib.Logic.Equiv.Fin.Basic

/-! Source `wick`, second proof: expanding the power of the covariance
quadratic form into actual ordered endpoint assignments. -/
noncomputable section
namespace ProSto.Gaussian

/-- The quadratic polynomial associated to a real covariance array. -/
def wickCovariancePolynomial {m : ℕ} (C : Fin m → Fin m → ℝ) : MvPolynomial (Fin m) ℝ :=
  ∑ i : Fin m, ∑ j : Fin m,
    MvPolynomial.C (C i j) * MvPolynomial.X i * MvPolynomial.X j

/-- Weight of an ordered sequence of n ordered pairs. -/
def wickOrderedPairWeight (n : ℕ) (C : Fin (2*n) → Fin (2*n) → ℝ)
    (g : Fin n × Fin 2 → Fin (2*n)) : ℝ :=
  ∏ r : Fin n, C (g (r, 0)) (g (r, 1))

/-- The actual expansion, before selecting the squarefree coefficient. -/
theorem wickCovariancePolynomial_pow_expansion (n : ℕ)
    (C : Fin (2*n) → Fin (2*n) → ℝ) :
    wickCovariancePolynomial C ^ n =
      ∑ g : Fin n × Fin 2 → Fin (2*n),
        MvPolynomial.C (wickOrderedPairWeight n C g) *
          ∏ p : Fin n × Fin 2, MvPolynomial.X (g p) := by
  classical
  apply MvPolynomial.funext
  intro a
  simp only [map_pow, wickCovariancePolynomial, MvPolynomial.eval_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_prod]
  let e : (Fin n × Fin 2 → Fin (2*n)) ≃ (Fin n → Fin (2*n) × Fin (2*n)) :=
    (Equiv.curry _ _ _).trans (Equiv.piCongrRight (fun _ => finTwoArrowEquiv _))
  have hs : (∑ g : Fin n × Fin 2 → Fin (2*n),
      wickOrderedPairWeight n C g * ∏ p : Fin n × Fin 2, a (g p)) =
      ∑ h : Fin n → Fin (2*n) × Fin (2*n),
        ∏ r : Fin n, C (h r).1 (h r).2 * a (h r).1 * a (h r).2 := by
    apply Fintype.sum_equiv e
    intro g
    change (∏ r : Fin n, C (g (r, 0)) (g (r, 1))) * (∏ p, a (g p)) =
      ∏ r : Fin n, C (g (r, 0)) (g (r, 1)) * a (g (r, 0)) * a (g (r, 1))
    rw [Fintype.prod_prod_type]
    simp_rw [Fin.prod_univ_two]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r _
    ring
  rw [hs]
  simpa [Fintype.sum_prod_type] using
    (Fintype.prod_sum (fun (_ : Fin n) (p : Fin (2*n) × Fin (2*n)) =>
      C p.1 p.2 * a p.1 * a p.2))

/-- A squarefree exponent selects exactly the bijective endpoint assignments. -/
theorem wick_flat_exponent_eq_iff_bijective (n : ℕ)
    (g : Fin n × Fin 2 → Fin (2*n)) :
    (∑ p : Fin n × Fin 2, Finsupp.single (g p) 1) = wickSquarefreeExponent (2*n) ↔
      Function.Bijective g := by
  classical
  constructor
  · intro he
    apply (Fintype.bijective_iff_surjective_and_card g).mpr
    refine ⟨?_, by simp [mul_comm]⟩
    intro i
    by_contra h
    have hmiss : ∀ p, g p ≠ i := by simpa using h
    have hh := congrArg (fun d : Fin (2*n) →₀ ℕ => d i) he
    simp [wickSquarefreeExponent, Finsupp.single_apply, hmiss] at hh
  · intro hg
    exact (Equiv.ofBijective g hg).sum_comp (fun i => Finsupp.single i 1)

/-- The squarefree coefficient is the sum over actual bijective labelings. -/
theorem wickCovariancePolynomial_squarefree_ordered (n : ℕ)
    (C : Fin (2*n) → Fin (2*n) → ℝ) :
    (wickCovariancePolynomial C ^ n).coeff (wickSquarefreeExponent (2*n)) =
      ∑ e : (Fin n × Fin 2) ≃ Fin (2*n), wickOrderedPairWeight n C e := by
  classical
  rw [wickCovariancePolynomial_pow_expansion]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  have hp (g : Fin n × Fin 2 → Fin (2*n)) :
      (∏ p : Fin n × Fin 2, (MvPolynomial.X (g p) : MvPolynomial (Fin (2*n)) ℝ)).coeff
        (wickSquarefreeExponent (2*n)) = if Function.Bijective g then 1 else 0 := by
    have he : (∏ p : Fin n × Fin 2, (MvPolynomial.X (g p) : MvPolynomial (Fin (2*n)) ℝ)) =
        MvPolynomial.monomial (∑ p, Finsupp.single (g p) 1) 1 := by
      rw [MvPolynomial.monomial_sum_one]
      rfl
    simp only [he, MvPolynomial.coeff_monomial, wick_flat_exponent_eq_iff_bijective]
  simp_rw [hp, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero]
  rw [Finset.sum_subtype (p := fun g : Fin n × Fin 2 → Fin (2*n) => Function.Bijective g)
    _ (by intro g; simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  exact Fintype.sum_equiv Equiv.bijectiveEquiv _ _ (fun _ => rfl)

end ProSto.Gaussian
