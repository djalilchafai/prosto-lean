import ProSto.Basics.StableDomainOfAttractionGaussianBoundaryScale

/-! The counterexample's normalization genuinely leaves the square-root
scale, even though its limiting universality class remains Gaussian. -/
open Real Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomainGaussianBoundaryScale_div_sqrt_tendsto :
    Tendsto (fun n : ℕ => stableDomainGaussianBoundaryScale n/Real.sqrt (n : ℝ)) atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hh := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hn)
  apply tendsto_atTop_mono' atTop ?_ hh
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn0
  change Real.sqrt (Real.log ((n : ℝ)+2)) ≤ stableDomainGaussianBoundaryScale n/Real.sqrt (n : ℝ)
  have hN : (0 : ℝ) < n := by exact_mod_cast hn0
  have hL : 0 ≤ Real.log ((n : ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hprod : (n : ℝ)*Real.log ((n : ℝ)+2) ≤ ((n : ℝ)+2)*Real.log ((n : ℝ)+2) := by
    nlinarith
  have hbound : Real.sqrt ((n : ℝ)*Real.log ((n : ℝ)+2)) ≤ stableDomainGaussianBoundaryScale n :=
    (Real.sqrt_le_sqrt hprod).trans (le_max_right _ _)
  rw [Real.sqrt_mul (Nat.cast_nonneg n)] at hbound
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hN)).mpr
  simpa only [mul_comm] using hbound

end ProSto.Basics
