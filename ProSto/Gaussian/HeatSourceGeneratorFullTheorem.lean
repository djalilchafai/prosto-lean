import ProSto.Gaussian.HeatPositiveDimensionSourceTheorem
import ProSto.Gaussian.HeatSourceGeneratorCore
import ProSto.Gaussian.HeatSourceGeneratorLimit

/-! The missing active generator clause of `ch-gaussiennes.tex:476`.
This is the classical pointwise generator on C_c², containing C_c∞. It does
not identify the full domain of a closed operator on C₀. The old heat
companion and its explicit positive-dimension dispersion scope are preserved. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ContDiff
noncomputable section
namespace ProSto.Gaussian

/-- Actual convolution action and its classical half-Laplacian generator. -/
structure SourceHeatClassicalGeneratorConclusions (n : ℕ) : Prop where
  action_zero : ∀ f : HeatGeneratorSpace n → ℝ, ∀ x, sourceHeatTestAction n 0 f x = f x
  action_semigroup : ∀ s t : ℝ≥0, ∀ f : HeatGeneratorSpace n → ℝ,
    Continuous f → ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) → ∀ x,
      sourceHeatTestAction n (s+t) f x =
        sourceHeatTestAction n s (fun z => sourceHeatTestAction n t f z) x
  smooth_core : ∀ f : HeatGeneratorSpace n → ℝ, ContDiff ℝ ∞ f →
    HasCompactSupport f → SourceHeatTestCore n f
  coordinate_laplacian : ∀ f : HeatGeneratorSpace n → ℝ, SourceHeatTestCore n f → ∀ x,
    sourceHeatTestLaplacian f x = ∑ i : Fin n,
      deriv (deriv (fun r : ℝ => f (x+r • ((EuclideanSpace.basisFun (Fin n) ℝ) i)))) 0
  generator : ∀ f : HeatGeneratorSpace n → ℝ, SourceHeatTestCore n f → ∀ x,
    Tendsto (fun t : ℝ≥0 => (sourceHeatTestAction n t f x-f x)/(t:ℝ))
      (𝓝[>] 0) (𝓝 ((1/2:ℝ)*sourceHeatTestLaplacian f x))

/-- The generator clause itself holds in every finite dimension, including zero. -/
theorem chaleur_classical_generator_source_theorem (n : ℕ) :
    SourceHeatClassicalGeneratorConclusions n := by
  exact {
    action_zero := sourceHeatTestAction_zero n
    action_semigroup := fun s t f hf C hC x => sourceHeatTestAction_semigroup n s t hf hC x
    smooth_core := fun f hf hc => sourceHeatTestCore_of_smooth hf hc
    coordinate_laplacian := fun f hf x => sourceHeatTestLaplacian_coordinates hf.1 x
    generator := fun f hf x => sourceHeatTestAction_generator hf x }

/-- All positive-dimensional heat clauses, now including the genuine classical
pointwise generator on the declared test core. -/
theorem chaleur_positive_dimension_with_generator_source_theorem (n : ℕ) (hn : 0 < n) :
    SourceHeatConclusions n ∧ SourceHeatClassicalGeneratorConclusions n :=
  ⟨chaleur_positive_dimension_source_theorem n hn,chaleur_classical_generator_source_theorem n⟩

end ProSto.Gaussian
