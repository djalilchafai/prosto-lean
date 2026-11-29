import ProSto.Gaussian.CochranRealBetaIntegralBridge

/-!
# Scaling the real beta integral to a Gamma convolution fiber

Source: `ch-gaussiennes.tex:308–312`. This is the real-valued beta integral
over `0..x` appearing after the common exponential has been factored out of
the Gamma convolution kernel.
-/

open MeasureTheory ProbabilityTheory Complex

namespace ProSto.Gaussian

theorem intervalIntegral_rpow_kernel_eq_scaled_beta
    (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    ∫ y in (0 : ℝ)..x, y ^ (a - 1) * (x - y) ^ (b - 1) =
      x ^ (a + b - 1) * beta a b := by
  have hscaled := Complex.betaIntegral_scaled (a : ℂ) (b : ℂ) hx
  have hfiberComplex :
      (∫ y in (0 : ℝ)..x, (y : ℂ) ^ ((a : ℂ) - 1) *
        ((x : ℂ) - y) ^ ((b : ℂ) - 1)) =
      ((∫ y in (0 : ℝ)..x, y ^ (a - 1) * (x - y) ^ (b - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : y ∈ Set.Icc (0 : ℝ) x := by
      simpa [Set.uIcc_of_le hx.le] using hy
    have hy0 : 0 ≤ y := hy'.1
    have hxy : 0 ≤ x - y := by linarith [hy'.2]
    have hexpA : (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) := by push_cast; ring
    have hexpB : (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hexpA, hexpB]
    have hfirst : (y : ℂ) ^ ((a - 1 : ℝ) : ℂ) = (y ^ (a - 1) : ℝ) :=
      (Complex.ofReal_cpow hy0 (a - 1)).symm
    have hsecond : ((x : ℂ) - y) ^ ((b - 1 : ℝ) : ℂ) =
        ((x - y) ^ (b - 1) : ℝ) := by
      rw [show (x : ℂ) - (y : ℂ) = ((x - y : ℝ) : ℂ) by norm_cast]
      exact (Complex.ofReal_cpow hxy (b - 1)).symm
    change (y : ℂ) ^ ((a - 1 : ℝ) : ℂ) *
      ((x : ℂ) - y) ^ ((b - 1 : ℝ) : ℂ) =
      ((y ^ (a - 1) * (x - y) ^ (b - 1) : ℝ) : ℂ)
    rw [hfirst, hsecond]
    simp only [Complex.ofReal_mul]
  have hscaledRe := congrArg Complex.re hscaled
  rw [hfiberComplex] at hscaledRe
  have hpowC : (x : ℂ) ^ ((a + b - 1 : ℝ) : ℂ) =
      (x ^ (a + b - 1) : ℝ) := (Complex.ofReal_cpow hx.le (a + b - 1)).symm
  have hexp : (a : ℂ) + b - 1 = ((a + b - 1 : ℝ) : ℂ) := by push_cast; ring
  have hBetaRe : (betaIntegral (a : ℂ) (b : ℂ)).re = beta a b :=
    (beta_eq_betaIntegralReal a b ha hb).symm
  rw [hexp, hpowC] at hscaledRe
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hscaledRe
  rw [hBetaRe] at hscaledRe
  exact hscaledRe

end ProSto.Gaussian
