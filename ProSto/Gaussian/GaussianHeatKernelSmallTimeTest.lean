import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The small-time Gaussian test-function limit

Source: `ch-gaussiennes.tex`, proof of `chaleur` (i), lines 516–525. The
source writes `Z_t` and `√t Z₁` as having the same law, then applies dominated
convergence to `f(√t Z₁)`. This module isolates that DCT step along every
nonnegative sequence `tₙ → 0`; the representation of the law of `Z_t` by the
scaled standard Gaussian is an explicit premise. It does not claim the full
weak-convergence theorem without that law-identification interface.
-/

open MeasureTheory ProbabilityTheory
open Topology
open scoped ENNReal
open Filter

namespace ProSto.Gaussian

/-- The law of `√t Z₁` when `Z₁` has the standard Gaussian law. -/
noncomputable def scaledStandardGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => Real.sqrt t • x)

/-- For a sequence of times tending to zero, a bounded continuous test has
expectation tending to its value at the origin under the scaled standard
Gaussian law. This is the dominated-convergence calculation in the source. -/
theorem tendsto_scaledStandardGaussian_test
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (f : EuclideanSpace ℝ ι → ℝ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun n => ∫ x, f x ∂scaledStandardGaussian (t n))
      atTop (𝓝 (f 0)) := by
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  have hsqrt : Tendsto (fun n => Real.sqrt (t n)) atTop (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ t) atTop (𝓝 0)
    simpa [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have hpoint (x : EuclideanSpace ℝ ι) :
      Tendsto (fun n => f (Real.sqrt (t n) • x)) atTop (𝓝 (f 0)) := by
    apply hf.continuousAt.tendsto.comp
    have hmul : Tendsto (fun n => Real.sqrt (t n) • x) atTop (𝓝 (0 : EuclideanSpace ℝ ι)) := by
      simpa using hsqrt.smul_const x
    exact hmul
  have hscaleMeas (n : ℕ) :
      Measurable (fun x : EuclideanSpace ℝ ι => Real.sqrt (t n) • x) :=
    ((continuous_const : Continuous
      (fun _ : EuclideanSpace ℝ ι => Real.sqrt (t n))).smul continuous_id).measurable
  have hDCT := tendsto_integral_of_dominated_convergence
    (μ := γ) (F := fun n x => f (Real.sqrt (t n) • x))
    (f := fun _ : EuclideanSpace ℝ ι => f 0) (fun _ => C)
    (fun n => (hf.comp (by fun_prop : Continuous (fun x : EuclideanSpace ℝ ι =>
      Real.sqrt (t n) • x))).aestronglyMeasurable)
    (integrable_const C)
    (fun n => Filter.Eventually.of_forall (fun x => hC (Real.sqrt (t n) • x)))
    (Filter.Eventually.of_forall hpoint)
  have hconst : ∫ x : EuclideanSpace ℝ ι, f 0 ∂γ = f 0 := by
    simp [γ]
  have hmap (n : ℕ) :
      ∫ x, f x ∂scaledStandardGaussian (t n) =
        ∫ x, f (Real.sqrt (t n) • x) ∂γ := by
    rw [scaledStandardGaussian]
    exact integral_map (hscaleMeas n).aemeasurable hf.aestronglyMeasurable
  have hDCT' : Tendsto (fun n => ∫ x, f (Real.sqrt (t n) • x) ∂γ)
      atTop (𝓝 (f 0)) := by
    simpa [hconst] using hDCT
  exact hDCT'.congr' (Filter.Eventually.of_forall fun n => (hmap n).symm)

/-- Source-facing version: if the laws `μ_t` are identified with the law of
`√t Z₁`, then their bounded-continuous test integrals converge to evaluation
at zero along any nonnegative sequence of times tending to zero. -/
theorem tendsto_smallTimeGaussian_test
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ℝ → Measure (EuclideanSpace ℝ ι))
    (hScaleLaw : ∀ s, 0 ≤ s → μ s = scaledStandardGaussian s)
    (t : ℕ → ℝ) (ht_nonneg : ∀ n, 0 ≤ t n)
    (ht : Tendsto t atTop (𝓝 0))
    (f : EuclideanSpace ℝ ι → ℝ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun n => ∫ x, f x ∂μ (t n)) atTop (𝓝 (f 0)) := by
  have hscaled : ∀ n, μ (t n) = scaledStandardGaussian (t n) :=
    fun n => hScaleLaw (t n) (ht_nonneg n)
  simp_rw [hscaled]
  exact tendsto_scaledStandardGaussian_test t ht f hf C hC

end ProSto.Gaussian
