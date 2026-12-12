import ProSto.Gaussian.MarcinkiewiczGaussianPolynomialRays
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The polynomial degree restriction from the actual complex integral
inequality. No probability characterization is assumed here.
-/

open Filter Set
open scoped Topology

noncomputable section
namespace ProSto.Gaussian

theorem marcinkiewiczGaussian_polynomial_degree_le_two
    (q : Polynomial ℝ) (h0 : q.eval 0 = 0)
    (hbound : ∀ z : ℂ, (q.aeval z).re ≤ (q.aeval (Complex.I*z.im)).re) :
    q.natDegree ≤ 2 := by
  by_contra hdeg
  have hn : 2 < q.natDegree := Nat.lt_of_not_ge hdeg
  have hqne : q ≠ 0 := by intro h; subst q; simpa using hn
  let n := q.natDegree
  let a := q.leadingCoeff
  have hAe (r : ℝ) : q.aeval (r : ℂ) = ((q.eval r : ℝ) : ℂ) :=
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval r q
  have hreal (t : ℝ) : q.eval t ≤ 0 := by
    have hh := hbound (t : ℂ)
    rw [show Complex.I*(t : ℂ).im = 0 by simp] at hh
    rw [hAe t, ← Complex.ofReal_zero, hAe 0] at hh
    simpa only [Complex.ofReal_re, h0] using hh
  have hlim : Tendsto (fun r : ℝ ↦ q.eval r / r^n) atTop (𝓝 a) := by
    have hh := marcinkiewiczGaussian_polynomial_ray_limit q 1
    simpa only [mul_one, hAe,
      Complex.ofReal_re, one_pow, Complex.one_re, n, a] using hh
  have ha0 : a ≤ 0 := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_nonpos_of_nonpos_of_nonneg (hreal r) (pow_nonneg hr.le n)
  have hane : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqne
  have ha : a < 0 := by rcases ha0.eq_or_lt with he | he; exact False.elim (hane he); exact he
  have hRay (w : ℂ) : a*(w^n).re ≤ a*((Complex.I*w.im)^n).re := by
    apply le_of_tendsto_of_tendsto (marcinkiewiczGaussian_polynomial_ray_limit q w)
      (marcinkiewiczGaussian_polynomial_ray_limit q (Complex.I*w.im))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hh := hbound ((r : ℂ)*w)
    have he : Complex.I*((r : ℂ)*w).im = (r : ℂ)*(Complex.I*w.im) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      push_cast
      ring
    rw [he] at hh
    exact div_le_div_of_nonneg_right hh (pow_nonneg hr.le n)
  have hnR : (2 : ℝ) < n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  let θ := Real.pi/(n : ℝ)
  have hθ0 : 0 < θ := div_pos Real.pi_pos hnpos
  have hθhi : θ < Real.pi/2 := by
    apply (div_lt_iff₀ hnpos).mpr
    nlinarith [mul_lt_mul_of_pos_left hnR Real.pi_pos]
  let w := Complex.exp ((θ : ℂ)*Complex.I)
  have hwPow : w^n = -1 := by
    rw [← Complex.exp_natCast_mul]
    have he : (n : ℂ)*((θ : ℂ)*Complex.I) = Real.pi*Complex.I := by
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
      dsimp [θ]
      push_cast
      field_simp [hnC]
    rw [he, Complex.exp_pi_mul_I]
  have hwre : 0 < w.re := by
    change 0 < (Complex.exp ((θ : ℂ)*Complex.I)).re
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθhi⟩
  have hwnorm : ‖w‖ = 1 := by simp [w, Complex.norm_exp]
  have hsq : w.re^2+w.im^2 = 1 := by
    have hh := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply, hwnorm] at hh
    nlinarith
  have him : |w.im| < 1 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [sq_abs]
    nlinarith [sq_pos_of_pos hwre]
  have hnorm : ‖(Complex.I*w.im)^n‖ < 1 := by
    rw [norm_pow, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact pow_lt_one₀ (abs_nonneg _) him (by omega)
  have hre : -1 < ((Complex.I*w.im)^n).re :=
    (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hnorm)).1
  have hineq := hRay w
  rw [hwPow] at hineq
  simp only [Complex.neg_re, Complex.one_re] at hineq
  have hprod : a*(((Complex.I*w.im)^n).re+1) < 0 := mul_neg_of_neg_of_pos ha (by linarith)
  nlinarith

end ProSto.Gaussian
