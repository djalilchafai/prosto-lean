import ProSto.Gaussian.CochranGammaBetaNormalization
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Real form of the beta integral

Source: `ch-gaussiennes.tex:308–312`.  This bridge relates the real power
kernel that occurs in the Gamma convolution calculation to Mathlib's complex
Beta integral.  It is a preparatory integral identity, not yet the measure
convolution theorem.
-/

open MeasureTheory ProbabilityTheory Complex

namespace ProSto.Gaussian

theorem betaIntegralReal_eq_intervalIntegral (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    beta a b = ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
  rw [beta_eq_betaIntegralReal a b ha hb]
  have hcomplex : betaIntegral (a : ℂ) (b : ℂ) =
      (∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) : ℝ) := by
    rw [betaIntegral, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    have ht0 : 0 ≤ t := by
      exact ht'.1
    have ht1 : 0 ≤ 1 - t := by
      linarith [ht'.2]
    have hexpA : (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) := by push_cast; ring
    have hexpB : (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hexpA, hexpB]
    have hfirst : (t : ℂ) ^ ((a - 1 : ℝ) : ℂ) = (t ^ (a - 1) : ℝ) :=
      (Complex.ofReal_cpow ht0 (a - 1)).symm
    have hsecond : (1 - (t : ℂ)) ^ ((b - 1 : ℝ) : ℂ) = ((1 - t) ^ (b - 1) : ℝ) := by
      rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by norm_cast]
      exact (Complex.ofReal_cpow ht1 (b - 1)).symm
    change (t : ℂ) ^ ((a - 1 : ℝ) : ℂ) *
      (1 - (t : ℂ)) ^ ((b - 1 : ℝ) : ℂ) =
      ((t ^ (a - 1) * (1 - t) ^ (b - 1) : ℝ) : ℂ)
    rw [hfirst, hsecond]
    simp only [Complex.ofReal_mul]
  rw [hcomplex]
  simp

end ProSto.Gaussian
