import ProSto.Gaussian.WickScalarGaussianMoments
import ProSto.Gaussian.WickCenteredSymmetry

/-!
# Actual scalar tests in the coefficient proof of Wick

Source: `ch-gaussiennes.tex:wick`, second proof. The variance is the actual
second moment of the linear test, including zero variance. Products and sums
are integrable by the Gaussian law, not by an extra moment contract.
-/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Gaussian

/-- Every centered Gaussian linear test has the source even moment formula. -/
theorem wick_centered_linearForm_even_moment
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → E)
    (hg : HasGaussianLaw X P) (hc : (∫ ω, X ω ∂P) = 0)
    (L : E →L[ℝ] ℝ) (n : ℕ) :
    (∫ ω, L (X ω) ^ (2 * n) ∂P) =
      (Nat.doubleFactorial (2 * n - 1) : ℝ) *
        (∫ ω, L (X ω) ^ 2 ∂P) ^ n := by
  have hl := hg.map_fun L
  have hm : (∫ ω, L (X ω) ∂P) = 0 := by
    rw [L.integral_comp_comm hg.integrable, hc, map_zero]
  have hv := variance_of_integral_eq_zero hl.aemeasurable hm
  have hLaw : P.map (fun ω => L (X ω)) =
      gaussianReal 0 (Var[fun ω => L (X ω); P]).toNNReal := by
    rw [hl.map_eq_gaussianReal, hm]
  have h := wick_gaussianReal_even_moment
    (Var[fun ω => L (X ω); P]).toNNReal n
  rw [← hLaw, integral_map hl.aemeasurable (by fun_prop)] at h
  rw [Real.coe_toNNReal _ (variance_nonneg _ _), hv] at h
  exact h

/-- The actual variance expansion from the second source proof. -/
theorem wick_linearCombination_second_moment
    {Ω E ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E}
    (hg : HasGaussianLaw X P) (s : Finset ι) (a : ι → ℝ) (L : ι → E →L[ℝ] ℝ) :
    (∫ ω, (∑ i ∈ s, a i * L i (X ω)) ^ 2 ∂P) =
      ∑ i ∈ s, ∑ j ∈ s, a i * a j * (∫ ω, L i (X ω) * L j (X ω) ∂P) := by
  classical
  have hi (i j : ι) : Integrable (fun ω => L i (X ω) * L j (X ω)) P :=
    (hg.map_fun (L i)).memLp_two.integrable_mul (hg.map_fun (L j)).memLp_two
  calc
    _ = ∫ ω, ∑ i ∈ s, ∑ j ∈ s,
        a i * a j * (L i (X ω) * L j (X ω)) ∂P := by
      congr 1
      funext ω
      rw [pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i ∈ s, ∑ j ∈ s, a i * a j *
        (∫ ω, L i (X ω) * L j (X ω) ∂P) := by
      rw [integral_finsetSum s (fun i _ => integrable_finsetSum s
        (fun j _ => (hi i j).const_mul (a i * a j)))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum s (fun j _ => (hi i j).const_mul (a i * a j))]
      simp_rw [integral_const_mul]

/-- The exact diagonal polynomial identity to which the source applies
coefficient comparison. No coefficient or pairing identity is assumed. -/
theorem wick_linearCombination_even_moment
    {Ω E ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → E)
    (hg : HasGaussianLaw X P) (hc : (∫ ω, X ω ∂P) = 0)
    (s : Finset ι) (a : ι → ℝ) (L : ι → E →L[ℝ] ℝ) (n : ℕ) :
    (∫ ω, (∑ i ∈ s, a i * L i (X ω)) ^ (2 * n) ∂P) =
      (Nat.doubleFactorial (2 * n - 1) : ℝ) *
        (∑ i ∈ s, ∑ j ∈ s,
          a i * a j * (∫ ω, L i (X ω) * L j (X ω) ∂P)) ^ n := by
  have h := wick_centered_linearForm_even_moment X hg hc (∑ i ∈ s, a i • L i) n
  simp only [sum_apply, smul_apply, smul_eq_mul] at h
  rw [wick_linearCombination_second_moment hg s a L] at h
  exact h

end ProSto.Gaussian
