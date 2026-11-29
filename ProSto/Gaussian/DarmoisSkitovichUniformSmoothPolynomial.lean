import ProSto.Gaussian.DarmoisSkitovichUniformDerivativeVanishing
import Mathlib.Analysis.Calculus.Taylor

/-! A common interval is retained in the smooth polynomial conclusion.
This is needed when smoothing indices vary and a fixed degree bound is
passed to the actual pointwise limit. -/
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_uniform_taylor (n : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (r : ℝ)
    (hiter : ∀ y : ℝ, |y| < r → iteratedDeriv (n+1) f y = 0)
    (x : ℝ) (hx : |x| < r) :
    f x = ∑ k ∈ Finset.range (n+1),
      ((k.factorial : ℝ)⁻¹ * x^k) * iteratedDeriv k f 0 := by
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
    have hyzero : iteratedDeriv (n+1) f y = 0 := hiter y (hybound.trans_lt hx)
    rw [hyzero, zero_mul, zero_div] at hTaylor
    have he : f x = taylorWithinEval f n (Set.uIcc 0 x) 0 x := sub_eq_zero.mp hTaylor
    rw [he, taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hx0))
      ((hf.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt) (left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]

theorem darmoisSkitovich_uniform_smooth_polynomial (n : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (r d : ℝ) (hd : 0 < d)
    (hz : ∀ x : ℝ, |x| < r → ∀ h : Fin (n+1) → ℝ, (∀ i, |h i| < d) →
      darmoisSkitovichIteratedDifference (List.ofFn h) f x = 0)
    (x : ℝ) (hx : |x| < r) :
    f x = ∑ k ∈ Finset.range (n+1),
      ((k.factorial : ℝ)⁻¹ * x^k) * iteratedDeriv k f 0 :=
  darmoisSkitovich_uniform_taylor n f hf r
    (fun y hy => darmoisSkitovich_smooth_derivative_at (n+1) f hf d hd y (hz y hy)) x hx

end ProSto.Gaussian
