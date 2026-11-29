import ProSto.Basics.IidRealLILClockRatios
import ProSto.Basics.IidRealLILLimitPerturbation

/-! The approximation errors are derived from actual spatial increments
between clock epochs and the vanishing excursion bound. -/

open Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_excursion_div_scale (M : ℕ → ℝ) (v : ℝ) (hv : 0 < v)
    (hM : Tendsto (fun n : ℕ => M n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => M n / iidRealLILWalkScale v n) atTop (𝓝 0) := by
  have hh := hM.mul (iidRealLIL_sqrt_nat_div_walk_scale v hv)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  field_simp [Real.sqrt_ne_zero'.mpr hn']

theorem iidRealLIL_clock_sample_approximation (B : ℝ≥0 → ℝ)
    (τ : ℕ → ℝ≥0) (hτ : Tendsto τ atTop atTop) (v : ℝ) (hv : 0 < v)
    (hr : Tendsto (fun n : ℕ => (τ n : ℝ) / n) atTop (𝓝 v))
    (hb : ∀ᶠ t in (atTop : Filter ℝ≥0), |B t / iidRealLILRealScale t| ≤ 2) :
    Tendsto (fun n => B (τ n) / iidRealLILWalkScale v n -
      B (τ n) / iidRealLILRealScale (τ n)) atTop (𝓝 0) := by
  have he := (iidRealLIL_clock_scale_ratio τ v hv hr).sub_const 1
  simp only [sub_self] at he
  have hp := iidRealLIL_bounded_mul_zero atTop
    (fun n => B (τ n) / iidRealLILRealScale (τ n))
    (fun n => iidRealLILRealScale (τ n) / iidRealLILWalkScale v n - 1)
    2 (by norm_num) (hτ.eventually hb) he
  have hn : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hs : Tendsto (fun t : ℝ≥0 => iidRealLILRealScale t) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((hn.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_atTop₀
        (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hn)))
  apply hp.congr'
  filter_upwards [(hs.comp hτ).eventually_gt_atTop 0,
    (iidRealLILWalkScale_tendsto v hv).eventually_gt_atTop 0] with n hs₁ hs₂
  dsimp only [Function.comp_def] at hs₁
  field_simp [hs₁.ne', hs₂.ne']
  <;> ring

theorem iidRealLIL_clock_inverse_approximation (B : ℝ≥0 → ℝ)
    (τ : ℕ → ℝ≥0) (h0 : τ 0 = 0) (hm : Monotone τ)
    (hτ : Tendsto τ atTop atTop) (v : ℝ) (hv : 0 < v)
    (hr : Tendsto (fun n : ℕ => (τ n : ℝ) / n) atTop (𝓝 v))
    (M : ℕ → ℝ)
    (hM : Tendsto (fun n : ℕ => M n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    (hbetween : ∀ n t, τ n ≤ t → t ≤ τ (n+1) → |B t - B (τ n)| ≤ M n)
    (hb : ∀ᶠ t in (atTop : Filter ℝ≥0), |B t / iidRealLILRealScale t| ≤ 2) :
    Tendsto (fun t : ℝ≥0 =>
      B (τ (iidRealLILClockIndex τ t)) / iidRealLILWalkScale v (iidRealLILClockIndex τ t) -
      B t / iidRealLILRealScale t) atTop (𝓝 0) := by
  let j := iidRealLILClockIndex τ
  have hj : Tendsto j atTop atTop := iidRealLILClockIndex_tendsto τ h0 hm hτ
  have hscale : ∀ᶠ t : ℝ≥0 in atTop, 0 < iidRealLILWalkScale v (j t) :=
    ((iidRealLILWalkScale_tendsto v hv).comp hj).eventually_gt_atTop 0
  have hmajor := (iidRealLIL_excursion_div_scale M v hv hM).comp hj
  have herr : Tendsto (fun t : ℝ≥0 =>
      (B t - B (τ (j t))) / iidRealLILWalkScale v (j t)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hmajor
    filter_upwards [hscale] with t ht
    have hbounds := iidRealLILClockIndex_bounds τ h0 hτ t
    have hh := hbetween (j t) t hbounds.1 hbounds.2.le
    simpa only [Function.comp_def, Real.norm_eq_abs, abs_div, abs_of_pos ht] using
      div_le_div_of_nonneg_right hh ht.le
  have hr' := (iidRealLIL_inverse_scale_ratio τ h0 hm hτ v hv hr).sub_const 1
  simp only [sub_self] at hr'
  have hprod := iidRealLIL_bounded_mul_zero atTop
    (fun t : ℝ≥0 => B t / iidRealLILRealScale t)
    (fun t : ℝ≥0 => iidRealLILRealScale t / iidRealLILWalkScale v (j t) - 1)
    2 (by norm_num) hb hr'
  have hh := hprod.sub herr
  simp only [sub_zero] at hh
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hs : Tendsto (fun t : ℝ≥0 => iidRealLILRealScale t) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((ht.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_atTop₀
        (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)))
  apply hh.congr'
  filter_upwards [hscale, hs.eventually_gt_atTop 0] with t ht₁ ht₂
  change _ = B (τ (j t)) / iidRealLILWalkScale v (j t) - B t / iidRealLILRealScale t
  field_simp [ht₁.ne', ht₂.ne']
  <;> ring

end ProSto.Basics
