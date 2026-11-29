import ProSto.Martingales.IIDStrongLawReverseSourceTheorem
import ProSto.Gaussian.GaussianExerciseMomentsFullSourceTheorem
import Mathlib.Probability.ProductMeasure

/-! Source ch-gaussiennes.tex:268–292: the actual iid Gaussian square average
and its square root converge almost surely to one. These are derived inputs to
the sphere projection limit, not an assumed normalization or a sphere law. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Gaussian

def sphereGaussianSquareAverage (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, Z i ω ^ 2) / (n : ℝ)

theorem sphereGaussian_square_average_strongLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sphereGaussianSquareAverage Z n ω) atTop (𝓝 1) := by
  let Q : ℕ → Ω → ℝ := fun i ω => Z i ω ^ 2
  have hQm (i : ℕ) : Measurable (Q i) := (hm i).pow_const 2
  have hQi : iIndepFun Q P := hi.comp (fun _ x => x ^ 2) (fun _ => by fun_prop)
  have hQlaw (i : ℕ) : IdentDistrib (Q i) (Q 0) P P :=
    ((hZ i).identDistrib (hZ 0)).comp (show Measurable (fun x : ℝ => x ^ 2) by fun_prop)
  have hMom := gaussianExerciseMoments_hasLaw (hZ 0) 2
  have hMean : (∫ ω, Q 0 ω ∂P) = 1 := by
    simpa [Q] using hMom.2
  have h := (ProSto.Martingales.iidStrongLaw_reverse_source Q hQm hQi hQlaw hMom.1).1
  simpa only [hMean, Q, sphereGaussianSquareAverage] using h

theorem sphereGaussian_radial_normalizer_strongLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Real.sqrt (sphereGaussianSquareAverage Z n ω))
      atTop (𝓝 1) := by
  filter_upwards [sphereGaussian_square_average_strongLaw P Z hm hi hZ] with ω hω
  simpa only [Function.comp_def, Real.sqrt_one] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp hω)

end ProSto.Gaussian
