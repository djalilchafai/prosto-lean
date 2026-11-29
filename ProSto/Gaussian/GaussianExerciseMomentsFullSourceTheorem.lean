import ProSto.Gaussian.GaussianExerciseMomentsSourceLaw

/-! Full Moments item of exovg.tex:40–41, on arbitrary probability spaces.
All natural moment orders are included; no moment finiteness or formula is
assumed. The double factorial at order zero encodes (-1)!!=1. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

theorem gaussianExerciseMoments_full_source
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) μ) :
    ∀ p : ℕ, Integrable (fun ω => X ω^p) μ ∧
      (∫ ω, X ω^p ∂μ) = if Even p then (Nat.doubleFactorial (p-1) : ℝ) else 0 :=
  gaussianExerciseMoments_hasLaw hX

/-- The same complete item for each actual coordinate of N(0,I_n).
In dimension zero there are no coordinates; no artificial coordinate is added. -/
theorem gaussianExerciseMoments_standardVector_full_source
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) μ) :
    ∀ (i : Fin n) (p : ℕ), Integrable (fun ω => (X ω i)^p) μ ∧
      (∫ ω, (X ω i)^p ∂μ) = if Even p then (Nat.doubleFactorial (p-1) : ℝ) else 0 :=
  gaussianExerciseMoments_standardVector hX

end ProSto.Gaussian
