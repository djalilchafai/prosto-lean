import ProSto.Gaussian.GaussianExerciseMomentsScalar
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Transport of every moment to actual random variables, including the
coordinates of the original standard Gaussian vectors on arbitrary spaces. -/
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
namespace ProSto.Gaussian

theorem gaussianExerciseMoments_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) μ) (p : ℕ) :
    Integrable (fun ω => X ω^p) μ ∧
      (∫ ω, X ω^p ∂μ) = if Even p then (Nat.doubleFactorial (p-1) : ℝ) else 0 := by
  refine ⟨hX.integrable_comp (gaussianExerciseMoments_integrable 0 1 p),?_⟩
  calc
    (∫ ω, X ω^p ∂μ) = ∫ x : ℝ, x^p ∂gaussianReal 0 1 :=
      hX.integral_comp (f := fun x : ℝ => x^p) (by fun_prop)
    _ = _ := gaussianExerciseMoments_standard p

theorem gaussianExerciseMoments_standardVector_coordinate_law (n : ℕ) (i : Fin n) :
    (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).map
      (fun x : EuclideanSpace ℝ (Fin n) => x i) = gaussianReal 0 1 := by
  rw [multivariateGaussian_zero_one,← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def] using
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq

theorem gaussianExerciseMoments_standardVector
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) μ)
    (i : Fin n) (p : ℕ) :
    Integrable (fun ω => (X ω i)^p) μ ∧
      (∫ ω, (X ω i)^p ∂μ) = if Even p then (Nat.doubleFactorial (p-1) : ℝ) else 0 := by
  have hc : HasLaw (fun x : EuclideanSpace ℝ (Fin n) => x i) (gaussianReal 0 1)
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    ⟨by fun_prop,gaussianExerciseMoments_standardVector_coordinate_law n i⟩
  exact gaussianExerciseMoments_hasLaw (hc.comp hX) p

end ProSto.Gaussian
