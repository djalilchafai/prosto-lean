import ProSto.Basics.IidRealLILClockIndex
import ProSto.Basics.IidRealLILScaleRatio

/-! Ratios for the actual first-crossing inverse of a clock. Flat epochs
are allowed. Both adjacent epochs have the same asymptotic slope, and the
observation time is squeezed between them. -/

open Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_clock_successor_ratio (τ : ℕ → ℝ≥0) (v : ℝ)
    (hr : Tendsto (fun n : ℕ => (τ n : ℝ) / n) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => (τ (n+1) : ℝ) / n) atTop (𝓝 v) := by
  have h₁ := hr.comp (tendsto_add_atTop_nat 1)
  have h₂ : Tendsto (fun n : ℕ => ((n : ℝ)+1)/(n : ℝ)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using
      (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
  have hh := h₁.mul h₂
  simp only [mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  dsimp only [Function.comp_def]
  push_cast
  field_simp

theorem iidRealLIL_clock_inverse_ratio (τ : ℕ → ℝ≥0) (h0 : τ 0 = 0)
    (hm : Monotone τ) (hτ : Tendsto τ atTop atTop) (v : ℝ)
    (hr : Tendsto (fun n : ℕ => (τ n : ℝ) / n) atTop (𝓝 v)) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ) / (iidRealLILClockIndex τ t : ℝ))
      atTop (𝓝 v) := by
  have hi := iidRealLILClockIndex_tendsto τ h0 hm hτ
  have hlo := hr.comp hi
  have hup := (iidRealLIL_clock_successor_ratio τ v hr).comp hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
  · filter_upwards [] with t
    exact div_le_div_of_nonneg_right
      (show (τ (iidRealLILClockIndex τ t) : ℝ) ≤ t from
        (iidRealLILClockIndex_bounds τ h0 hτ t).1) (Nat.cast_nonneg _)
  · filter_upwards [] with t
    exact div_le_div_of_nonneg_right
      (show (t : ℝ) ≤ τ (iidRealLILClockIndex τ t + 1) from
        (iidRealLILClockIndex_bounds τ h0 hτ t).2.le) (Nat.cast_nonneg _)

theorem iidRealLIL_clock_scale_ratio (τ : ℕ → ℝ≥0) (v : ℝ) (hv : 0 < v)
    (hr : Tendsto (fun n : ℕ => (τ n : ℝ) / n) atTop (𝓝 v)) :
    Tendsto (fun n => iidRealLILRealScale (τ n) / iidRealLILWalkScale v n)
      atTop (𝓝 1) :=
  iidRealLIL_scale_ratio_of_ratio atTop (fun n => (τ n : ℝ))
    (fun n : ℕ => (n : ℝ)) v hv tendsto_natCast_atTop_atTop hr

theorem iidRealLIL_inverse_scale_ratio (τ : ℕ → ℝ≥0) (h0 : τ 0 = 0)
    (hm : Monotone τ) (hτ : Tendsto τ atTop atTop) (v : ℝ) (hv : 0 < v)
    (hr : Tendsto (fun n : ℕ => (τ n : ℝ) / n) atTop (𝓝 v)) :
    Tendsto (fun t : ℝ≥0 => iidRealLILRealScale t /
      iidRealLILWalkScale v (iidRealLILClockIndex τ t)) atTop (𝓝 1) := by
  exact iidRealLIL_scale_ratio_of_ratio atTop (fun t : ℝ≥0 => (t : ℝ))
    (fun t => (iidRealLILClockIndex τ t : ℝ)) v hv
    (tendsto_natCast_atTop_atTop.comp (iidRealLILClockIndex_tendsto τ h0 hm hτ))
    (iidRealLIL_clock_inverse_ratio τ h0 hm hτ v hr)

end ProSto.Basics
