import ProSto.Gaussian.GaussianExerciseWickProducts
import ProSto.Gaussian.VgcovSourceIndependence

/-! Mixed coordinate monomials of centered Gaussian vectors, as described in
`ch-gaussiennes.tex`, lines 611–616. -/

open MeasureTheory ProbabilityTheory

noncomputable section
namespace ProSto.Gaussian

/-- Label each factor in a monomial by its coordinate, repeating coordinate i
exactly αᵢ times. -/
def wickMonomialCoordinate {d m : ℕ} (α : Fin d → ℕ) (h : m = ∑ i, α i) (j : Fin m) : Fin d :=
  (finSigmaFinEquiv.symm (Fin.cast h j)).1

private theorem wickMonomial_product {d m : ℕ} (α : Fin d → ℕ) (h : m = ∑ i, α i)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∏ j : Fin m, x (wickMonomialCoordinate α h j)) = ∏ i, x i ^ α i := by
  subst m
  change (∏ j, x (finSigmaFinEquiv.symm j).1) = _
  rw [finSigmaFinEquiv.symm.prod_comp (fun z : (i : Fin d) × Fin (α i) => x z.1),
    Fintype.prod_sigma]
  simp

/-- Odd total degree gives zero expectation. At every even total degree,
the mixed moment is the Wick pairing sum of the given covariance entries
for the repeated coordinate indices, including singular covariance. -/
theorem centered_gaussian_mixed_monomial_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (hX : HasLaw X (multivariateGaussian 0 K) P) (α : Fin d → ℕ) :
    let M := ∫ ω, ∏ i, (X ω i) ^ α i ∂P
    Integrable (fun ω => ∏ i, (X ω i) ^ α i) P ∧
      (Odd (∑ i, α i) → M = 0) ∧
      ∀ n (h : 2 * n = ∑ i, α i), M =
        ∑ A : WickPairing (2 * n), wickPairingWeight A (fun j k =>
          K (wickMonomialCoordinate α h j) (wickMonomialCoordinate α h k)) := by
  have := hX.hasGaussianLaw.isProbabilityMeasure
  let f {m : ℕ} (h : m = ∑ i, α i) (j : Fin m) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    EuclideanSpace.proj (wickMonomialCoordinate α h j)
  have hp {m : ℕ} (h : m = ∑ i, α i) (x : EuclideanSpace ℝ (Fin d)) :
      (∏ j, f h j x) = ∏ i, x i ^ α i := wickMonomial_product α h x
  have hint := gaussianExerciseWick_products_integrable hX _ (f rfl)
  refine ⟨by simpa only [hp] using hint, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have h : 2 * n + 1 = ∑ i, α i := by omega
    simpa only [hp] using gaussianExerciseWick_odd_product hX n (f h)
  · intro n h
    have he := gaussianExerciseWick_even_product hX n (f h)
    simp only [hp] at he
    rw [he]
    have hm (i : Fin d) : (∫ ω, X ω i ∂P) = 0 := by
      have heval := (EuclideanSpace.proj i).integral_comp_comm hX.hasGaussianLaw.integrable
      simpa only [gaussianExerciseWick_actual_mean hX, map_zero, EuclideanSpace.coe_proj] using heval
    have hg := canonicalGaussian_coordinate_gaussian X hX.hasGaussianLaw
    have hc (i j : Fin d) : (∫ ω, X ω i * X ω j ∂P) = K i j := by
      have hij := canonicalGaussian_coordinate_covariance X 0 K hK hX i j
      rwa [covariance_eq_sub (hg.eval i).memLp_two (hg.eval j).memLp_two, hm, zero_mul,
        sub_zero] at hij
    simp only [f, EuclideanSpace.coe_proj, hc]

end ProSto.Gaussian
