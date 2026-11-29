import ProSto.Gaussian.DarmoisSkitovichMollification

/-! Compactly supported convolution preserves a genuine local
finite-difference equation on a common smaller spatial interval. -/
open MeasureTheory Filter
open scoped Topology Convolution
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_mollified_local_equation (n m : ℕ) (f : ℝ → ℝ)
    (hf : Continuous f) (R r d : ℝ)
    (hR : r + (darmoisSkitovichBump m).rOut ≤ R)
    (hraw : ∀ u : ℝ, |u| < R → ∀ h : Fin n → ℝ, (∀ i, |h i| < d) →
      darmoisSkitovichIteratedDifference (List.ofFn h) f u = 0)
    (x : ℝ) (hx : |x| < r) (h : Fin n → ℝ) (hh : ∀ i, |h i| < d) :
    darmoisSkitovichIteratedDifference (List.ofFn h) (darmoisSkitovichMollify m f) x = 0 := by
  rw [darmoisSkitovichMollify_difference m f hf]
  change (∫ y : ℝ, (darmoisSkitovichBump m).normed volume y *
    darmoisSkitovichIteratedDifference (List.ofFn h) f (x-y)) = 0
  apply integral_eq_zero_of_ae
  apply Filter.Eventually.of_forall
  intro y
  change (darmoisSkitovichBump m).normed volume y *
    darmoisSkitovichIteratedDifference (List.ofFn h) f (x-y) = 0
  by_cases hy : (darmoisSkitovichBump m).normed volume y = 0
  · simp only [hy, zero_mul]
  · have hs : y ∈ Function.support ((darmoisSkitovichBump m).normed volume) := hy
    rw [(darmoisSkitovichBump m).support_normed_eq] at hs
    have hyabs : |y| < (darmoisSkitovichBump m).rOut := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs
    have hb : |x-y| ≤ |x|+|y| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le x 0 y
    have hxy : |x-y| < R :=
      (hb.trans_lt (add_lt_add hx hyabs)).trans_le hR
    rw [hraw (x-y) hxy h hh, mul_zero]

end ProSto.Gaussian
