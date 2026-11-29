import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Analytic centering-phase estimate used after the original-law
exponent and squared-centering bounds have been derived. No logarithm or
global nonvanishing of a characteristic function is required. -/
open Filter Real
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_characteristic_centering_limit (χ : ℕ → ℂ) (r : ℕ → ℝ)
    (t : ℝ) (L : ℂ) (hr : Tendsto r atTop (𝓝 0))
    (hrsq : Tendsto (fun n : ℕ => (n : ℝ)*(r n)^2) atTop (𝓝 0))
    (hχ : Tendsto (fun n : ℕ => (n : ℂ)*(χ n-1-((t*r n : ℝ) : ℂ)*Complex.I))
      atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n : ℂ)*
      (Complex.exp (-((t*r n : ℝ) : ℂ)*Complex.I)*χ n-1)) atTop (𝓝 L) := by
  let z : ℕ → ℂ := fun n => ((t*r n : ℝ) : ℂ)*Complex.I
  have hz : Tendsto z atTop (𝓝 0) := by
    have hh := ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hr.const_mul t)).mul_const Complex.I)
    simpa only [Function.comp_def,z,mul_zero,Complex.ofReal_zero,zero_mul] using hh
  have hp : Tendsto (fun n => Complex.exp (-(z n))) atTop (𝓝 1) := by
    simpa only [Function.comp_def,neg_zero,Complex.exp_zero] using
      Complex.continuous_exp.continuousAt.tendsto.comp hz.neg
  have hunit (n : ℕ) : ‖Complex.exp (-(z n))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [z]
  have hbound (n : ℕ) :
      ‖(n : ℂ)*Complex.exp (-(z n))*((1+z n)-Complex.exp (z n))‖ ≤
        (t^2*((n : ℝ)*(r n)^2))*Real.exp (|t| * |r n|) := by
    have ht := Complex.norm_exp_sub_sum_le_norm_mul_exp (z n) 2
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,
      Nat.factorial_zero,Nat.cast_one,div_one,pow_one,Nat.factorial_one] at ht
    have hzn : ‖z n‖ = |t| * |r n| := by simp [z,norm_mul,abs_mul]
    rw [hzn,norm_sub_rev] at ht
    rw [norm_mul,norm_mul,Complex.norm_natCast,hunit,mul_one]
    apply (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)).trans_eq
    rw [mul_pow,sq_abs,sq_abs]
    ring
  have hupper : Tendsto (fun n : ℕ => (t^2*((n : ℝ)*(r n)^2))*
      Real.exp (|t| * |r n|)) atTop (𝓝 0) := by
    have hh := (hrsq.const_mul (t^2)).mul
      (Real.continuous_exp.continuousAt.tendsto.comp (hr.abs.const_mul |t|))
    simpa only [Function.comp_def,abs_zero,mul_zero,zero_mul,Real.exp_zero,mul_one] using hh
  have herror := squeeze_zero_norm hbound hupper
  have hmain := hp.mul hχ
  simp only [one_mul] at hmain
  have hh := hmain.add herror
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [] with n
  have hprod : Complex.exp (-(z n))*Complex.exp (z n) = 1 := by
    rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  change Complex.exp (-(z n))*((n : ℂ)*(χ n-1-z n))+
      (n : ℂ)*Complex.exp (-(z n))*((1+z n)-Complex.exp (z n)) = _
  have he : -((t*r n : ℝ) : ℂ)*Complex.I = -(z n) := by dsimp [z]; ring
  rw [he]
  calc
    _ = (n : ℂ)*(Complex.exp (-(z n))*χ n-
        Complex.exp (-(z n))*Complex.exp (z n)) := by ring
    _ = _ := by rw [hprod]

end ProSto.Basics
