import ProSto.Poisson.OrderStatisticsUniformGapLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual polynomial tail integrals for the gap density. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem orderStatisticsUniform_gap_primitive (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => -(1-x)^n) ((n : ℝ)*(1-x)^(n-1)) x := by
  have h := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow n).neg
  have he : (-((fun x : ℝ => 1) - id)^n : ℝ → ℝ) = (fun x : ℝ => -(1-x)^n) := by
    funext t
    rfl
  rw [he] at h
  simpa only [zero_sub,mul_neg,mul_one,neg_neg,Pi.sub_apply,id_eq] using h

theorem orderStatisticsUniform_gap_polynomial_integral (n : ℕ) (l r : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    (∫⁻ x in Ioo l r, ENNReal.ofReal ((n : ℝ)*(1-x)^(n-1)) ∂volume) =
      ENNReal.ofReal ((1-l)^n-(1-r)^n) := by
  have hc : Continuous (fun x : ℝ => (n : ℝ)*(1-x)^(n-1)) := by fun_prop
  have hi : IntegrableOn (fun x : ℝ => (n : ℝ)*(1-x)^(n-1)) (Ioo l r) volume :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo l r)] (fun x : ℝ => (n : ℝ)*(1-x)^(n-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hh : 0 ≤ 1-x := by linarith [hx.2]
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
  congr 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => orderStatisticsUniform_gap_primitive n x) (hc.intervalIntegrable l r)
  rw [intervalIntegral.integral_of_le hlr,integral_Ioc_eq_integral_Ioo] at he
  simpa only [neg_sub_neg] using he

end ProSto.Poisson
