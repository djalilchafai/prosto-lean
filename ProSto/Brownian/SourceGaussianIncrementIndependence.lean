import ProSto.Brownian.SourceGaussianIncrementSecondMoment
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Independence and Gaussian interval laws from the diagonal increment
covariance in the reverse Brownian characterization (French lines 311–315). -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- The increments along an ordered grid are mutually independent and each has
the centered Gaussian law with variance equal to the corresponding time gap. -/
theorem gaussian_min_kernel_independent_increment_laws
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hG : IsGaussianProcess X P) (hMean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hMoment : ∀ s t, ∫ ω, X s ω * X t ω ∂P = min (s : ℝ) (t : ℝ))
    {n : ℕ} (u : Fin (n + 1) → ℝ≥0) (hu : Monotone u) :
    let D := fun (i : Fin n) ω => X (u i.succ) ω - X (u i.castSucc) ω
    iIndepFun D P ∧ ∀ i, HasLaw (D i) (gaussianReal 0 (u i.succ - u i.castSucc)) P := by
  let D := fun (i : Fin n) ω => X (u i.succ) ω - X (u i.castSucc) ω
  change iIndepFun D P ∧ ∀ i, HasLaw (D i) (gaussianReal 0 (u i.succ - u i.castSucc)) P
  obtain ⟨hJoint, hCenter⟩ := gaussian_successive_increment_vector_centered hG hMean u
  have hCov (i j : Fin n) : covariance (D i) (D j) P =
      if i = j then (u i.succ : ℝ) - u i.castSucc else 0 := by
    obtain ⟨h₁, h₂⟩ := gaussian_successive_increment_covariance_diagonal hG hMean hMoment u hu i j
    exact h₁.trans h₂
  constructor
  · exact hJoint.iIndepFun_of_covariance_eq_zero fun i j hij => (hCov i j).trans (ite_eq_right hij)
  · intro i
    have hScalar : HasGaussianLaw (D i) P := hJoint.eval i
    have hVar : Var[D i; P] = ((u i.succ - u i.castSucc : ℝ≥0) : ℝ) := by
      rw [← covariance_self hScalar.aemeasurable, hCov, ite_eq_left rfl,
        NNReal.coe_sub (hu (Fin.castSucc_le_succ i))]
    refine ⟨hScalar.aemeasurable, ?_⟩
    simpa only [show (∫ ω, D i ω ∂P) = 0 from hCenter i, hVar, Real.toNNReal_coe] using
      hScalar.map_eq_gaussianReal

end ProSto.Brownian
