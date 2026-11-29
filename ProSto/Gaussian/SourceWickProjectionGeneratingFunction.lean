import ProSto.Gaussian.WickLinearCombinationMoments
import Mathlib.Analysis.Complex.TaylorSeries

/-! The weighted Gaussian projection in the second Wick proof, lines 635–645,
and the characteristic-function series interpretation in comments 665–668. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Gaussian

private theorem gaussian_projection_moment_series {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {v : ℝ≥0} (hY : HasLaw Y (gaussianReal 0 v) P) (z : ℂ) :
    HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * (z ^ k * ∫ ω, (Y ω : ℂ) ^ k ∂P))
      (Complex.exp ((v : ℂ) * z ^ 2 / 2)) := by
  let F := complexMGF id (gaussianReal 0 v)
  have hF : ∀ w, F w = Complex.exp ((v : ℂ) * w ^ 2 / 2) := by
    intro w
    simp [F, complexMGF_id_gaussianReal]
  have hf : Differentiable ℂ F := by rw [funext hF]; fun_prop
  have hd (k : ℕ) : iteratedDeriv k F 0 = ∫ ω, (Y ω : ℂ) ^ k ∂P := by
    refine Eq.trans (b := ∫ x : ℝ, (x : ℂ)^k ∂gaussianReal 0 v) ?_
      (hY.integral_comp (f := fun x : ℝ => (x : ℂ)^k) (by fun_prop)).symm
    simp [F, iteratedDeriv_complexMGF (X := id) (μ := gaussianReal 0 v) (z := 0) (by simp) k]
  simpa only [sub_zero, smul_eq_mul, hd, hF] using Complex.hasSum_taylorSeries_of_entire hf 0 z

/-- The weighted original coordinates have the printed scalar Gaussian law,
variance and even moments. Their complex moment series recovers the exponential
generating function, and the imaginary axis gives the characteristic function. -/
theorem wick_weighted_projection_generating_function {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (X : Ω → EuclideanSpace ℝ (Fin (2*n))) (hm : Measurable X)
    (hg : GaussianScalarTests (P.map X)) (hc : (∫ ω, X ω ∂P) = 0) (a : Fin (2*n) → ℝ) :
    let Y := fun ω => ∑ i, a i * X ω i
    let V := ∑ i, ∑ j, a i * a j * ∫ ω, X ω i * X ω j ∂P
    0 ≤ V ∧ HasLaw Y (gaussianReal 0 V.toNNReal) P ∧ Var[Y; P] = V ∧
      (∫ ω, Y ω ^ (2*n) ∂P) = (Nat.doubleFactorial (2*n-1) : ℝ) * V ^ n ∧
      (∀ z : ℂ, HasSum (fun k : ℕ =>
        (k.factorial : ℂ)⁻¹ * (z ^ k * ∫ ω, (Y ω : ℂ) ^ k ∂P))
        (Complex.exp ((V : ℂ) * z ^ 2 / 2))) ∧
      (∀ t : ℝ, charFun (P.map Y) t = Complex.exp (-(V : ℂ) * (t : ℂ)^2 / 2)) := by
  intro Y V
  let L (i : Fin (2*n)) : EuclideanSpace ℝ (Fin (2*n)) →L[ℝ] ℝ := EuclideanSpace.proj i
  let A := ∑ i, a i • L i
  have he (ω : Ω) : A (X ω) = Y ω := by simp [A, L, Y, sum_apply, smul_apply, smul_eq_mul]
  have hX : HasGaussianLaw X P := ⟨hm.aemeasurable, gaussianScalarTests_isGaussian hg⟩
  have hY : HasGaussianLaw Y P := by simpa only [he] using hX.map_fun A
  have hmean : (∫ ω, Y ω ∂P) = 0 := by
    simp_rw [← he, A.integral_comp_comm hX.integrable, hc, map_zero]
  have hv : Var[Y; P] = V := by
    rw [variance_of_integral_eq_zero hY.aemeasurable hmean]
    exact wick_linearCombination_second_moment hX Finset.univ a L
  have hv0 : 0 ≤ V := hv ▸ variance_nonneg Y P
  have hl : HasLaw Y (gaussianReal 0 V.toNNReal) P :=
    ⟨hY.aemeasurable, by rw [hY.map_eq_gaussianReal, hmean, hv]⟩
  refine ⟨hv0, hl, hv, wick_linearCombination_even_moment X hX hc Finset.univ a L n, ?_, ?_⟩
  · intro z
    simpa [Real.coe_toNNReal _ hv0] using gaussian_projection_moment_series hl z
  · intro t
    rw [hl.map_eq, charFun_gaussianReal]
    simp [Real.coe_toNNReal _ hv0, neg_div]

/-- On the imaginary axis the series of original moments, weighted by the
powers of it, sums to the characteristic function of the original projection. -/
theorem wick_projection_characteristic_moment_series {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {v : ℝ≥0} (hY : HasLaw Y (gaussianReal 0 v) P) (t : ℝ) :
    HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ *
      (((t : ℂ) * Complex.I) ^ k * ∫ ω, (Y ω : ℂ) ^ k ∂P)) (charFun (P.map Y) t) := by
  rw [hY.map_eq, charFun_gaussianReal]
  convert gaussian_projection_moment_series hY ((t : ℂ) * Complex.I) using 1
  congr 1
  simp [mul_pow, Complex.I_sq]
  ring

end ProSto.Gaussian
