import ProSto.Gaussian.DarmoisSkitovichDifferenceConvolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! A concrete normalized compactly supported smoothing sequence. Every
normalization, smoothness and approximation property comes from the actual
bump convolution, not a polynomial/characteristic-function contract. -/
open MeasureTheory ContinuousLinearMap Filter
open scoped Convolution Topology ContDiff
noncomputable section
namespace ProSto.Gaussian

def darmoisSkitovichBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (1 / ((n:ℝ)+1)) / 2
  rOut := 1 / ((n:ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hh : 0 < 1 / ((n:ℝ)+1) := by positivity
    linarith

def darmoisSkitovichMollify (n : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (darmoisSkitovichBump n).normed volume ⋆ f

theorem darmoisSkitovichMollify_contDiff (n : ℕ) (f : ℝ → ℝ) (hf : Continuous f) :
    ContDiff ℝ ∞ (darmoisSkitovichMollify n f) := by
  exact (darmoisSkitovichBump n).hasCompactSupport_normed.contDiff_convolution_left
    (lsmul ℝ ℝ) (darmoisSkitovichBump n).contDiff_normed hf.locallyIntegrable

theorem darmoisSkitovichMollify_tendsto (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    Tendsto (fun n => darmoisSkitovichMollify n f x) atTop (𝓝 (f x)) := by
  exact ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure ℝ))
    (φ := darmoisSkitovichBump) tendsto_one_div_add_atTop_nhds_zero_nat hf x

theorem darmoisSkitovichMollify_difference (n : ℕ) (f : ℝ → ℝ)
    (hf : Continuous f) (hs : List ℝ) :
    darmoisSkitovichIteratedDifference hs (darmoisSkitovichMollify n f) =
      darmoisSkitovichMollify n (darmoisSkitovichIteratedDifference hs f) := by
  exact darmoisSkitovichIteratedDifference_convolution _ f
    (darmoisSkitovichBump n).hasCompactSupport_normed
    (darmoisSkitovichBump n).continuous_normed hf hs

end ProSto.Gaussian
