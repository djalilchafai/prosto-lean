import ProSto.Markov.ReversibilitySourceMatrixIdentity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.L2Space

/-! Actual countable transition-row measures and the Tonelli identity used
by the source Jensen proof in `revfonc`. Infinite total invariant mass and
zero singleton masses are allowed. -/
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceKernelRowMeasure (K : E → E → ℝ≥0∞) (x : E) : Measure E :=
  Measure.sum (fun y => K x y • Measure.dirac y)

theorem sourceKernelRowMeasure_singleton (K : E → E → ℝ≥0∞) (x y : E) :
    sourceKernelRowMeasure K x {y} = K x y := by
  classical
  simp [sourceKernelRowMeasure, Measure.sum_apply, Measure.smul_apply,
    Pi.single_apply]

theorem sourceKernelRowMeasure_probability (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (x : E) :
    IsProbabilityMeasure (sourceKernelRowMeasure K x) := by
  constructor
  simpa [sourceKernelRowMeasure, Measure.sum_apply, Measure.smul_apply] using hK x

theorem sourceKernelRowMeasure_lintegral (K : E → E → ℝ≥0∞) (x : E) (f : E → ℝ≥0∞) :
    ∫⁻ y, f y ∂sourceKernelRowMeasure K x = ∑' y, f y * K x y := by
  rw [lintegral_countable']
  simp only [sourceKernelRowMeasure_singleton]

theorem sourceInvariant_double_lintegral (μ : Measure E) (K : E → E → ℝ≥0∞)
    (hi : ∀ y, ∑' x, μ {x} * K x y = μ {y}) (f : E → ℝ≥0∞) :
    ∫⁻ x, ∫⁻ y, f y ∂sourceKernelRowMeasure K x ∂μ = ∫⁻ y, f y ∂μ := by
  simp_rw [sourceKernelRowMeasure_lintegral]
  rw [lintegral_countable', lintegral_countable']
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  calc
    (∑' y, ∑' x, f y * K x y * μ {x}) =
        ∑' y, f y * (∑' x, μ {x} * K x y) := by
      simp_rw [← ENNReal.tsum_mul_left]
      congr 1 with y
      apply tsum_congr
      intro x
      ring
    _ = ∑' y, f y * μ {y} := by simp only [hi]

theorem sourceDetailedBalance_measure_invariant (μ : Measure E) (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1)
    (hb : SourceDetailedBalance (fun x => μ {x}) K) :
    ∀ y, ∑' x, μ {x} * K x y = μ {y} := by
  intro y
  calc
    (∑' x, μ {x} * K x y) = ∑' x, μ {y} * K y x :=
      tsum_congr (fun x => hb x y)
    _ = μ {y} := by rw [ENNReal.tsum_mul_left, hK, mul_one]

end ProSto.Markov
