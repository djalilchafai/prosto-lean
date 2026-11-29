import ProSto.Gaussian.HeatSourceLongTimeLaws
import ProSto.Gaussian.HeatSourceEquation
import ProSto.Gaussian.HeatZeroDimensionBoundary

/-!
# Complete heat theorem with explicit positive-dimension scope

Source `ch-gaussiennes.tex:chaleur`. The companion theorem below explicitly
requires n>0 for dispersion, and therefore does not silently certify the
unqualified source in zero dimension. The separate counterexample records
that boundary. All other clauses are already proved in every dimension.
-/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Gaussian

/-- Actual laws, density, differential equation, semigroup and both limits. -/
structure SourceHeatConclusions (n : ℕ) : Prop where
  gaussian_law : ∀ t : ℝ≥0, sourceHeatLaw n t = multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  initial : sourceHeatLaw n 0 = Measure.dirac 0
  small_time : Tendsto (fun t : ℝ≥0 => (sourceHeatLaw n t).toProbabilityMeasure) (𝓝 0)
    (𝓝 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))).toProbabilityMeasure)
  dispersion : ∀ I : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet I →
    Bornology.IsBounded I → Tendsto (fun t : ℝ≥0 => (sourceHeatLaw n t I).toReal) atTop (𝓝 0)
  conditional_probability : ∀ (t : ℝ≥0), 0 < t →
    ∀ I : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet I → Bornology.IsBounded I →
      volume I ≠ 0 → IsProbabilityMeasure (sourceHeatConditionalLaw n t I)
  uniform_probability : ∀ I : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded I →
    volume I ≠ 0 → IsProbabilityMeasure (sourceHeatUniformLaw n I)
  conditional_uniform_limit : ∀ I : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet I →
    Bornology.IsBounded I → volume I ≠ 0 →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Continuous f →
        ∀ C : ℝ, (∀ x, ‖f x‖ ≤ C) →
          Tendsto (fun t : ℝ≥0 => ∫ x, f x ∂sourceHeatConditionalLaw n t I) atTop
            (𝓝 (∫ x, f x ∂sourceHeatUniformLaw n I))
  density : ∀ t : ℝ≥0, 0 < t → sourceHeatLaw n t =
    volume.withDensity (fun x => ENNReal.ofReal (sourceHeatKernel n t x))
  heat_equation : ∀ t : ℝ, 0 < t → ∀ x : EuclideanSpace ℝ (Fin n),
    deriv (fun s : ℝ => sourceHeatKernel n s x) t = (1 / 2 : ℝ) * sourceHeatLaplacian n t x
  semigroup : ∀ s t : ℝ≥0, (sourceHeatLaw n s) ∗ (sourceHeatLaw n t) = sourceHeatLaw n (s+t)

/-- Complete positive-dimensional companion, retaining the source proof:
scaling/DCT, density numerator and denominator DCT, and explicit derivatives.
The positive-dimension premise is explicit and used only for dispersion. -/
theorem chaleur_positive_dimension_source_theorem (n : ℕ) (hn : 0 < n) :
    SourceHeatConclusions n := by
  exact {
    gaussian_law := sourceHeatLaw_eq_multivariateGaussian n
    initial := sourceHeatLaw_zero n
    small_time := sourceHeatLaw_tendsto_zero n
    dispersion := sourceHeatLaw_longTime_mass n hn
    conditional_probability := sourceHeatConditionalLaw_probability n
    uniform_probability := sourceHeatUniformLaw_probability n
    conditional_uniform_limit := sourceHeatConditionalLaw_tendsto_uniform n
    density := sourceHeatLaw_density n
    heat_equation := sourceHeatKernel_heatEquation n
    semigroup := sourceHeatLaw_convolution n }

end ProSto.Gaussian
