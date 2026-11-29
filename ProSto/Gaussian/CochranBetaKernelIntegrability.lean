import ProSto.Gaussian.CochranScaledBetaIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Integrability of the scaled beta kernel

The endpoint singularities of the Gamma convolution kernel are controlled by
Mathlib's convergence theorem for the Beta integral, followed by the affine
change of variable `y ↦ y/x`. This module supplies the integrability needed
to pass between Bochner and ENNReal integrals.
-/

open MeasureTheory ProbabilityTheory Complex Set

namespace ProSto.Gaussian

private noncomputable def betaKernel (a b : ℝ) (t : ℝ) : ℝ :=
  t ^ (a - 1) * (1 - t) ^ (b - 1)

theorem integrableOn_gammaFiber_rpowKernel
    (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    IntegrableOn (fun y : ℝ => y ^ (a - 1) * (x - y) ^ (b - 1))
      (Ioc 0 x) volume := by
  have hBetaComplex : IntervalIntegrable
      (fun t : ℝ => (t : ℂ) ^ ((a : ℂ) - 1) *
        (1 - (t : ℂ)) ^ ((b : ℂ) - 1)) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa using ha) (by simpa using hb)
  have hBetaComplexOn : IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ ((a : ℂ) - 1) *
        (1 - (t : ℂ)) ^ ((b : ℂ) - 1)) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      hBetaComplex
  have hBetaRealOn : IntegrableOn (betaKernel a b) (Ioc 0 1) volume := by
    apply (IntegrableOn.iff_ofReal (𝕜 := ℂ)).2
    apply hBetaComplexOn.congr_fun
      (s := Ioc 0 1) (g := fun t : ℝ => ((betaKernel a b t : ℝ) : ℂ)) ?_
      measurableSet_Ioc
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    have hA : (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) := by push_cast; ring
    have hB : (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hA, hB]
    have hpowA : (t : ℂ) ^ ((a - 1 : ℝ) : ℂ) = (t ^ (a - 1) : ℝ) :=
      (Complex.ofReal_cpow ht0 (a - 1)).symm
    have hpowB : (1 - (t : ℂ)) ^ ((b - 1 : ℝ) : ℂ) =
        ((1 - t) ^ (b - 1) : ℝ) := by
      rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by norm_cast]
      exact (Complex.ofReal_cpow ht1 (b - 1)).symm
    change (t : ℂ) ^ ((a - 1 : ℝ) : ℂ) *
      (1 - (t : ℂ)) ^ ((b - 1 : ℝ) : ℂ) =
      ((betaKernel a b t : ℝ) : ℂ)
    rw [hpowA, hpowB]
    simp only [Complex.ofReal_mul, betaKernel]
  have hBetaInterval : IntervalIntegrable (betaKernel a b) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
      hBetaRealOn
  have hScaled : IntervalIntegrable
      (fun y : ℝ => betaKernel a b (x⁻¹ * y)) volume 0 x := by
    simpa [div_eq_mul_inv, hx.ne'] using
      (hBetaInterval.comp_mul_left (c := x⁻¹))
  have hScaledOn : IntegrableOn
      (fun y : ℝ => betaKernel a b (x⁻¹ * y)) (Ioc 0 x) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp hScaled
  have hKernelEq : EqOn
      (fun y : ℝ => y ^ (a - 1) * (x - y) ^ (b - 1))
      (fun y : ℝ => x ^ (a + b - 2) * betaKernel a b (x⁻¹ * y)) (Ioc 0 x) := by
    intro y hy
    have hy0 : 0 ≤ y := hy.1.le
    have hyx : y ≤ x := hy.2
    have hfactor₁ : y = x * (x⁻¹ * y) := by field_simp
    have hfactor₂ : x - y = x * (1 - x⁻¹ * y) := by field_simp
    change y ^ (a - 1) * (x - y) ^ (b - 1) =
      x ^ (a + b - 2) * betaKernel a b (x⁻¹ * y)
    have hz0 : 0 ≤ x⁻¹ * y := by positivity
    have hz1 : x⁻¹ * y ≤ 1 := by
      calc
        x⁻¹ * y = y / x := by field_simp [hx.ne']
        _ ≤ 1 := (div_le_one hx).2 hyx
    calc
      y ^ (a - 1) * (x - y) ^ (b - 1) =
          (x * (x⁻¹ * y)) ^ (a - 1) * (x * (1 - x⁻¹ * y)) ^ (b - 1) := by
        exact congrArg₂ (· * ·)
          (congrArg (fun z : ℝ => z ^ (a - 1)) hfactor₁)
          (congrArg (fun z : ℝ => z ^ (b - 1)) hfactor₂)
      _ = (x ^ (a - 1) * (x⁻¹ * y) ^ (a - 1)) *
          (x ^ (b - 1) * (1 - x⁻¹ * y) ^ (b - 1)) := by
        rw [Real.mul_rpow hx.le hz0, Real.mul_rpow hx.le (by linarith)]
      _ = (x ^ (a - 1) * x ^ (b - 1)) *
          ((x⁻¹ * y) ^ (a - 1) * (1 - x⁻¹ * y) ^ (b - 1)) := by ring
      _ = x ^ (a + b - 2) * betaKernel a b (x⁻¹ * y) := by
        rw [← Real.rpow_add hx]
        rw [show (a - 1) + (b - 1) = a + b - 2 by ring]
        rfl
  exact IntegrableOn.congr_fun (hScaledOn.const_mul _) hKernelEq.symm measurableSet_Ioc

end ProSto.Gaussian
