import ProSto.Basics.StableDomainOfAttractionGaussianBoundaryUniformRemainder
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Positive-all-indices normalization for the infinite-variance Gaussian
boundary example. The logarithmic moment and error normalizations are
derived, rather than assumed as characteristic-limit contracts. -/
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableDomainGaussianBoundaryScale (n : ℕ) : ℝ :=
  max 1 (Real.sqrt (((n : ℝ)+2)*Real.log ((n : ℝ)+2)))

theorem stableDomainGaussianBoundaryScale_pos (n : ℕ) : 0 < stableDomainGaussianBoundaryScale n :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem stableDomainGaussianBoundaryScale_tendsto : Tendsto stableDomainGaussianBoundaryScale atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hn
  have hs := Real.tendsto_sqrt_atTop.comp (hn.atTop_mul_atTop₀ hl)
  apply hs.congr'
  filter_upwards [hs.eventually_ge_atTop (1 : ℝ)] with n h
  exact (max_eq_right h).symm

theorem stableDomainGaussianBoundaryScale_eventually_sqrt : ∀ᶠ n : ℕ in atTop,
    stableDomainGaussianBoundaryScale n = Real.sqrt (((n : ℝ)+2)*Real.log ((n : ℝ)+2)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hs := Real.tendsto_sqrt_atTop.comp (hn.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp hn))
  filter_upwards [hs.eventually_ge_atTop (1 : ℝ)] with n h
  exact max_eq_right h

theorem stableDomainGaussianBoundaryScale_eventually_sq : ∀ᶠ n : ℕ in atTop,
    (stableDomainGaussianBoundaryScale n)^2 = ((n : ℝ)+2)*Real.log ((n : ℝ)+2) := by
  filter_upwards [stableDomainGaussianBoundaryScale_eventually_sqrt] with n hn
  rw [hn,Real.sq_sqrt]
  exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))

theorem stableDomainGaussianBoundaryScale_eventually_log : ∀ᶠ n : ℕ in atTop,
    Real.log (stableDomainGaussianBoundaryScale n) =
      (Real.log ((n : ℝ)+2)+Real.log (Real.log ((n : ℝ)+2)))/2 := by
  filter_upwards [stableDomainGaussianBoundaryScale_eventually_sqrt] with n hn
  have hb : 0 < (n : ℝ)+2 := by positivity
  have hl : 0 < Real.log ((n : ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [hn,Real.log_sqrt (mul_nonneg hb.le hl.le),Real.log_mul hb.ne' hl.ne']

theorem stableDomainGaussianBoundaryScale_error_ratio :
    Tendsto (fun n : ℕ => (n : ℝ)/(stableDomainGaussianBoundaryScale n)^2) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hh := (tendsto_natCast_div_add_atTop (2 : ℝ)).mul
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).div_atTop
      (Real.tendsto_log_atTop.comp hn))
  simp only [one_mul,mul_zero] at hh
  apply hh.congr'
  filter_upwards [stableDomainGaussianBoundaryScale_eventually_sq] with n hn
  rw [hn]
  dsimp only [Function.comp_def]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
  ring

theorem stableDomainGaussianBoundaryScale_moment_ratio :
    Tendsto (fun n : ℕ => (n : ℝ)*Real.log (stableDomainGaussianBoundaryScale n)/
      (stableDomainGaussianBoundaryScale n)^2) atTop (𝓝 (1/2 : ℝ)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hn
  have hr := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have hinner := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hr).div_const 2
  have hh := (tendsto_natCast_div_add_atTop (2 : ℝ)).mul hinner
  norm_num only [add_zero,mul_one,one_mul] at hh
  apply hh.congr'
  filter_upwards [stableDomainGaussianBoundaryScale_eventually_sq,
    stableDomainGaussianBoundaryScale_eventually_log] with n hs hlog
  rw [hs,hlog]
  have hb : (n : ℝ)+2 ≠ 0 := by positivity
  have hL : Real.log ((n : ℝ)+2) ≠ 0 := (Real.log_pos
    (show 1 < (n : ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  dsimp only [Function.comp_def,id_eq]
  field_simp [hb,hL]
  <;> ring

end ProSto.Basics
