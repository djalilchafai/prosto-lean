import ProSto.Brownian.QuadraticVariationVarianceLimit
import ProSto.Brownian.QuadraticVariationFiniteSecondMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.HasLaw

/-!
# From the centered second moment to `L²` convergence

Source: `ch-brownien.tex`, proof of `bmvar`, item (i), lines 536–544,
followed by item (ii), lines 548–561.

The displayed second-moment limit is converted to convergence of the `L²`
seminorm using Mathlib's integral formula for `lpNorm`. A separate hypothesis
states that each centered error belongs to `MemLp`; this module does not yet
derive that fact for the finite sums from the Gaussian increment hypotheses.
-/

open MeasureTheory Filter
open ProbabilityTheory
open scoped Topology ENNReal

namespace ProSto.Brownian

/-- A vanishing integral of the squared error yields convergence of its
`eLpNorm` of order two, provided each error belongs to `MemLp`. -/
theorem quadratic_variation_second_moment_to_eLpNorm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (error : ℕ → Ω → ℝ)
    (hMem : ∀ n, MemLp (error n) (2 : ℝ≥0∞) P)
    (hMoment : Tendsto (fun n => ∫ ω, (error n ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (error n) (2 : ℝ≥0∞) P) atTop (𝓝 0) := by
  have hLpNorm : Tendsto (fun n => lpNorm (error n) (2 : ℝ≥0∞) P)
      atTop (𝓝 0) := by
    have hSqrt : Tendsto
        (fun n => Real.sqrt (∫ ω, (error n ω) ^ 2 ∂P)) atTop (𝓝 0) := by
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp hMoment
      convert h using 1 <;> first | rfl | simp
    have hEq (n : ℕ) : lpNorm (error n) (2 : ℝ≥0∞) P =
        Real.sqrt (∫ ω, (error n ω) ^ 2 ∂P) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
        (hMem n).aestronglyMeasurable]
      simp [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, sq_abs]
    simpa only [hEq] using hSqrt
  have hOfReal : Tendsto
      (fun n => ENNReal.ofReal (lpNorm (error n) (2 : ℝ≥0∞) P))
      atTop (𝓝 (ENNReal.ofReal 0)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLpNorm
  have hEq (n : ℕ) : eLpNorm (error n) (2 : ℝ≥0∞) P =
      ENNReal.ofReal (lpNorm (error n) (2 : ℝ≥0∞) P) :=
    (ofReal_lpNorm (hMem n)).symm
  simpa only [hEq, ENNReal.ofReal_zero] using hOfReal

/-- Apply the second-moment-to-`L²` implication to the quadratic-variation
errors from the variance-limit theorem. The hypotheses about increments are
exactly those needed there, with `hErrorMemLp` exposing the remaining
finite-sum integrability obligation. -/
theorem quadratic_variation_error_eLpNorm_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hProbability : IsProbabilityMeasure P)
    (increment : ℕ → ℕ → Ω → ℝ)
    (dt : ℕ → ℕ → ℝ) (numSteps : ℕ → ℕ)
    (u v : ℝ) (mesh : ℕ → ℝ)
    (hIndependent : ∀ n m,
      ProbabilityTheory.iIndepFun (fun i : Fin m => increment n i) P)
    (hStepNonneg : ∀ n i, i ∈ Finset.range (numSteps n) → 0 ≤ dt n i)
    (hStepLaw : ∀ n i, i ∈ Finset.range (numSteps n) →
      ProbabilityTheory.HasLaw (increment n i)
        (ProbabilityTheory.gaussianReal 0 (dt n i).toNNReal) P)
    (hLength : ∀ n, (∑ i ∈ Finset.range (numSteps n), dt n i) = v - u)
    (hStepBound : ∀ n i, i ∈ Finset.range (numSteps n) → dt n i ≤ mesh n)
    (hMeshTendsto : Tendsto mesh atTop (𝓝 0))
    (hErrorMemLp : ∀ n, MemLp
      (fun ω => (∑ i ∈ Finset.range (numSteps n), |increment n i ω| ^ 2) - (v - u))
      (2 : ℝ≥0∞) P) :
    Tendsto (fun n => eLpNorm
      (fun ω => (∑ i ∈ Finset.range (numSteps n), |increment n i ω| ^ 2) - (v - u))
      (2 : ℝ≥0∞) P) atTop (𝓝 0) := by
  apply quadratic_variation_second_moment_to_eLpNorm
  · exact hErrorMemLp
  · exact quadratic_variation_centered_second_moment_tendsto hProbability
      increment dt numSteps u v mesh hIndependent hStepNonneg hStepLaw hLength
      hStepBound hMeshTendsto

end ProSto.Brownian
