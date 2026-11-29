import ProSto.Gaussian.DarmoisSkitovichSmoothDerivativeVanishing
import Mathlib.Analysis.Calculus.Taylor

/-! Smooth local finite-difference equations give an actual local Taylor
polynomial. This is an analytic intermediate stage; removal of smoothness
and the probability characterization are separate obligations. -/
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_smooth_local_polynomial (n : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f)
    (hz : ∀ᶠ z : ℝ × (Fin (n+1) → ℝ) in 𝓝 (0,0),
      darmoisSkitovichIteratedDifference (List.ofFn z.2) f z.1 = 0) :
    ∃ r > 0, ∀ x : ℝ, |x| < r →
      f x = ∑ k ∈ Finset.range (n+1),
        ((k.factorial : ℝ)⁻¹ * x^k) * iteratedDeriv k f 0 := by
  have hv := darmoisSkitovich_smooth_derivative_vanishing (n+1) f hf hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨r,hr,fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · subst x
    have ht := taylor_within_apply f n Set.univ 0 0
    rw [taylorWithinEval_self] at ht
    simpa only [sub_zero, iteratedDerivWithin_univ, smul_eq_mul] using ht
  · obtain ⟨y, hy, hTaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (Ne.symm hx0) ((hf.of_le (by simp : (n+1 : ℕ∞ω) ≤ ∞)).contDiffOn)
    have hybound : |y| ≤ |x| := by
      rcases le_total (0 : ℝ) x with hpos | hneg
      · simp only [Set.uIoo, min_eq_left hpos, max_eq_right hpos, Set.mem_Ioo] at hy
        rw [abs_of_nonneg hpos]
        exact abs_le.mpr ⟨by linarith,hy.2.le⟩
      · simp only [Set.uIoo, min_eq_right hneg, max_eq_left hneg, Set.mem_Ioo] at hy
        rw [abs_of_nonpos hneg]
        exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hyzero : iteratedDeriv (n+1) f y = 0 := hball (by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hybound.trans_lt hx)
    rw [hyzero, zero_mul, zero_div] at hTaylor
    have he : f x = taylorWithinEval f n (Set.uIcc 0 x) 0 x := sub_eq_zero.mp hTaylor
    rw [he, taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hx0))
      ((hf.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt) (left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]

end ProSto.Gaussian
