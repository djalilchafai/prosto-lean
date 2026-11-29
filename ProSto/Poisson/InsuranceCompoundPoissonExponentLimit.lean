import ProSto.Poisson.InsuranceCompoundPoissonTaylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual compound-Poisson characteristic exponent has its Gaussian
limit using only the actual second moment. The real time parameter is treated
along every divergent sequence, ready for Lévy's theorem. -/
open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology
noncomputable section
namespace ProSto.Poisson

theorem insuranceCompoundPoisson_exponent_limit
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (rate ξ : ℝ) (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => (rate * t n : ℂ) *
      (charFun ν (ξ / Real.sqrt (t n)) - 1 -
        (∫ x, x ∂ν : ℝ) * (ξ / Real.sqrt (t n)) * I))
      atTop (𝓝 (-(rate * (∫ x, x^2 ∂ν) * ξ^2 : ℝ) / 2 : ℂ)) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  let u : ℕ → ℝ := fun n => ξ / Real.sqrt (t n)
  let m : ℝ := ∫ x, x ∂ν
  let a : ℝ := ∫ x, x^2 ∂ν
  let R : ℕ → ℂ := fun n => charFun ν (u n) -
    (1 + (m : ℂ) * u n * I - (a : ℂ) * (u n)^2 / 2)
  have hpos : ∀ᶠ n in atTop, 0 < t n := ht.eventually_gt_atTop 0
  have hu : Tendsto u atTop (𝓝 0) := by
    have hi := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ht)
    simpa only [u, div_eq_mul_inv, mul_zero, Function.comp_def] using hi.const_mul ξ
  have hrem : R =o[atTop] (fun n => (u n)^2) :=
    (insuranceCompoundPoisson_charFun_taylor ν hν).comp_tendsto hu
  have hratio : Tendsto (fun n => ((u n)^2)⁻¹ • R n) atTop (𝓝 (0 : ℂ)) :=
    hrem.tendsto_inv_smul_nhds_zero
  have hscale : Tendsto (fun n => t n * (u n)^2) atTop (𝓝 (ξ^2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hpos] with n hn
    dsimp [u]
    have hs := Real.sq_sqrt hn.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hn)]
    nlinarith
  have herror : Tendsto (fun n => (rate * t n : ℂ) * R n) atTop (𝓝 (0 : ℂ)) := by
    have hscaleC := Complex.continuous_ofReal.continuousAt.tendsto.comp hscale
    have hh := (hscaleC.const_mul (rate : ℂ)).mul hratio
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hpos] with n hn
    have hu0 : u n ≠ 0 := div_ne_zero hξ (ne_of_gt (Real.sqrt_pos.mpr hn))
    simp only [RCLike.real_smul_eq_coe_mul, Function.comp_apply]
    push_cast
    have huC : (u n : ℂ) ≠ 0 := by exact_mod_cast hu0
    field_simp [huC]
    <;> ac_rfl
  have hmain : Tendsto (fun n => -(rate : ℂ) * a * (t n * (u n)^2) / 2)
      atTop (𝓝 (-(rate * a * ξ^2 : ℝ) / 2 : ℂ)) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hscale
    convert (hc.const_mul (-(rate : ℂ) * a)).div_const (2 : ℂ) using 1
    · funext n
      simp only [Function.comp_apply]
      push_cast
      ring
    · push_cast
      ring
  have hh := hmain.add herror
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards with n
  dsimp [R, u, m, a]
  push_cast
  ring

end ProSto.Poisson
