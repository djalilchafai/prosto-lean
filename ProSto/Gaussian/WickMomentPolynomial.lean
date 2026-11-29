import ProSto.Gaussian.WickLinearCombinationMoments
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The polynomial equality in the coefficient-comparison proof of Wick

Source: `ch-gaussiennes.tex:wick`, second proof. The left polynomial is
constructed by expanding the actual power and integrating each term; no
coefficient comparison or pairing formula is assumed.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

/-- Expansion of the actual m-th moment in formal scalar weights. -/
def wickMomentPolynomial
    {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (X : Ω → E) (L : ι → E →L[ℝ] ℝ) (m : ℕ) : MvPolynomial ι ℝ :=
  ∑ j : Fin m → ι,
    MvPolynomial.C (∫ ω, ∏ k : Fin m, L (j k) (X ω) ∂P) *
      ∏ k : Fin m, MvPolynomial.X (j k)

/-- The covariance quadratic polynomial uses actual pairwise expectations. -/
def wickSecondMomentPolynomial
    {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (X : Ω → E) (L : ι → E →L[ℝ] ℝ) : MvPolynomial ι ℝ :=
  ∑ i : ι, ∑ j : ι,
    MvPolynomial.C (∫ ω, L i (X ω) * L j (X ω) ∂P) *
      MvPolynomial.X i * MvPolynomial.X j

/-- Evaluation recovers the actual moment, with all integrability derived. -/
theorem wickMomentPolynomial_eval
    {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → E)
    (hg : HasGaussianLaw X P) (L : ι → E →L[ℝ] ℝ) (m : ℕ) (a : ι → ℝ) :
    MvPolynomial.eval a (wickMomentPolynomial P X L m) =
      ∫ ω, (∑ i : ι, a i * L i (X ω)) ^ m ∂P := by
  classical
  have hi (j : Fin m → ι) : Integrable
      (fun ω => ∏ k : Fin m, a (j k) * L (j k) (X ω)) P := by
    simp_rw [Finset.prod_mul_distrib]
    exact (wick_linearForm_product_integrable hg Finset.univ (fun k => L (j k))).const_mul _
  have hp (ω : Ω) : (∑ i : ι, a i * L i (X ω)) ^ m =
      ∑ j : Fin m → ι, ∏ k : Fin m, a (j k) * L (j k) (X ω) := by
    simpa using (Fintype.prod_sum (fun (_ : Fin m) (i : ι) => a i * L i (X ω)))
  simp_rw [hp]
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  simp only [wickMomentPolynomial, MvPolynomial.eval_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_prod, MvPolynomial.eval_X]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [Finset.prod_mul_distrib, integral_const_mul]
  ring

/-- The literal polynomial identity just before source coefficient extraction. -/
theorem wickMomentPolynomial_even_identity
    {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → E)
    (hg : HasGaussianLaw X P) (hc : (∫ ω, X ω ∂P) = 0)
    (L : ι → E →L[ℝ] ℝ) (n : ℕ) :
    wickMomentPolynomial P X L (2 * n) =
      MvPolynomial.C (Nat.doubleFactorial (2 * n - 1) : ℝ) *
        wickSecondMomentPolynomial P X L ^ n := by
  apply MvPolynomial.funext
  intro a
  rw [wickMomentPolynomial_eval X hg]
  simp only [map_mul, map_pow, wickSecondMomentPolynomial, MvPolynomial.eval_sum,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  have h := wick_linearCombination_even_moment X hg hc Finset.univ a L n
  convert h using 1
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end ProSto.Gaussian
