import ProSto.Brownian.QuadraticVariationFiniteSecondMoment
import Mathlib.Topology.Basic

/-!
# Vanishing centered second-moment bound for quadratic variation

This is the limiting step at the end of `bmvar` (i), source lines 536–544.
It concludes only that the centered second moments tend to zero. It makes no
claim here about convergence in probability, convergence in an `L²` norm, or
almost-sure convergence.
-/

open MeasureTheory Filter
open ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace ProSto.Brownian

/-- For partitions of a fixed interval, the centered second moments of the
quadratic-variation sums tend to zero when their meshes tend to zero.

For each partition, independence and centered Gaussian laws are supplied for
its finite list of increments. The pointwise second-moment estimate is exactly
`quadratic_variation_centered_second_moment_bound`; the final step is the
real squeeze against `2 * mesh n * (v-u)`. -/
theorem quadratic_variation_centered_second_moment_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hProbability : IsProbabilityMeasure P)
    (increment : ℕ → ℕ → Ω → ℝ)
    (dt : ℕ → ℕ → ℝ) (numSteps : ℕ → ℕ)
    (u v : ℝ) (mesh : ℕ → ℝ)
    (hIndependent : ∀ n m, iIndepFun (fun i : Fin m => increment n i) P)
    (hStepNonneg : ∀ n i, i ∈ Finset.range (numSteps n) → 0 ≤ dt n i)
    (hStepLaw : ∀ n i, i ∈ Finset.range (numSteps n) →
      HasLaw (increment n i) (gaussianReal 0 (dt n i).toNNReal) P)
    (hLength : ∀ n,
      (∑ i ∈ Finset.range (numSteps n), dt n i) = v - u)
    (hStepBound : ∀ n i, i ∈ Finset.range (numSteps n) → dt n i ≤ mesh n)
    (hMeshTendsto : Tendsto mesh atTop (𝓝 0)) :
    Tendsto
      (fun n => ∫ ω,
        ((∑ i ∈ Finset.range (numSteps n), |increment n i ω| ^ 2) - (v - u)) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hUpper : Tendsto (fun n => 2 * mesh n * (v - u)) atTop (𝓝 0) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      hMeshTendsto.mul_const (2 * (v - u))
  have hMomentNonneg (n : ℕ) :
      0 ≤ ∫ ω,
        ((∑ i ∈ Finset.range (numSteps n), |increment n i ω| ^ 2) - (v - u)) ^ 2 ∂P :=
    integral_nonneg (fun ω => sq_nonneg _)
  have hMomentBound (n : ℕ) :
      ∫ ω,
        ((∑ i ∈ Finset.range (numSteps n), |increment n i ω| ^ 2) - (v - u)) ^ 2 ∂P ≤
          2 * mesh n * (v - u) := by
    exact quadratic_variation_centered_second_moment_bound
      (increment n) (dt n) (numSteps n) hProbability (hIndependent n)
      (fun i hi => hStepNonneg n i hi)
      (fun i hi => hStepLaw n i hi)
      u v (mesh n) (hLength n) (fun i hi => hStepBound n i hi)
  exact squeeze_zero hMomentNonneg hMomentBound hUpper

end ProSto.Brownian
