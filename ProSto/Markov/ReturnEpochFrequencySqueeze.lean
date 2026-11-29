import ProSto.Markov.SingletonVisitCountInversion
import Mathlib.Analysis.SpecificLimits.Basic

/-! The deterministic adjacent-return squeeze in source `ergoret`, retaining
both finite and infinite mean limits. The hypotheses of this arithmetic
lemma are established for the actual return epochs in the preceding stages. -/
open Filter
open scoped Topology
namespace ProSto.Markov

/-- The source factor (N_n-1)/N_n tends to one. -/
theorem returnCount_predecessor_ratio (N : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => ((N n-1 : ℕ) : ℝ) / (N n : ℝ)) atTop (𝓝 1) := by
  have hNr : Tendsto (fun n => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hi := tendsto_inv_atTop_zero.comp hNr
  have hl : Tendsto (fun n => 1 - (N n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hi
  apply hl.congr'
  filter_upwards [hN.eventually_ge_atTop 1] with n hn
  rw [Nat.cast_sub hn]
  push_cast
  have hn0 : (N n : ℝ) ≠ 0 := by exact_mod_cast (show N n ≠ 0 by omega)
  field_simp

/-- Finite-mean epoch averages imply the reciprocal occupation frequency. -/
theorem returnEpoch_frequency_squeeze_finite
    (T N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hb : ∀ᶠ n in atTop, T (N n-1) ≤ n ∧ n ≤ T (N n))
    (m : ℝ) (hm : m ≠ 0)
    (hT : Tendsto (fun n => (T n : ℝ)/(n : ℝ)) atTop (𝓝 m)) :
    Tendsto (fun n => (N n : ℝ)/(n : ℝ)) atTop (𝓝 m⁻¹) := by
  have hp := (tendsto_sub_atTop_nat 1).comp hN
  have hlo := (hT.comp hp).mul (returnCount_predecessor_ratio N hN)
  have hup := hT.comp hN
  have he : (fun n => ((T (N n-1) : ℝ)/((N n-1 : ℕ) : ℝ)) *
      (((N n-1 : ℕ) : ℝ)/(N n : ℝ))) =ᶠ[atTop]
      fun n => (T (N n-1) : ℝ)/(N n : ℝ) := by
    filter_upwards [hN.eventually_ge_atTop 2] with n hn
    have hnp : ((N n-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N n-1 ≠ 0 by omega)
    field_simp
  have hlow : Tendsto (fun n => (T (N n-1) : ℝ)/(N n : ℝ)) atTop (𝓝 m) := by
    simpa using hlo.congr' he
  have hmid : Tendsto (fun n : ℕ => (n : ℝ)/(N n : ℝ)) atTop (𝓝 m) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
    · filter_upwards [hb] with n hn
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn.1) (Nat.cast_nonneg _)
    · filter_upwards [hb] with n hn
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn.2) (Nat.cast_nonneg _)
  simpa only [inv_div] using hmid.inv₀ hm

/-- Infinite-mean epoch averages imply zero occupation frequency. -/
theorem returnEpoch_frequency_squeeze_infinite
    (T N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hb : ∀ᶠ n in atTop, T (N n-1) ≤ n)
    (hT : Tendsto (fun n => (T n : ℝ)/(n : ℝ)) atTop atTop) :
    Tendsto (fun n => (N n : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
  have hp := (tendsto_sub_atTop_nat 1).comp hN
  have hlo := (hT.comp hp).atTop_mul_pos (show (0 : ℝ) < 1 by norm_num)
    (returnCount_predecessor_ratio N hN)
  have he : (fun n => ((T (N n-1) : ℝ)/((N n-1 : ℕ) : ℝ)) *
      (((N n-1 : ℕ) : ℝ)/(N n : ℝ))) =ᶠ[atTop]
      fun n => (T (N n-1) : ℝ)/(N n : ℝ) := by
    filter_upwards [hN.eventually_ge_atTop 2] with n hn
    have hnp : ((N n-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N n-1 ≠ 0 by omega)
    field_simp
  have hlow : Tendsto (fun n => (T (N n-1) : ℝ)/(N n : ℝ)) atTop atTop := hlo.congr' he
  have hmid : Tendsto (fun n : ℕ => (n : ℝ)/(N n : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hlow
    filter_upwards [hb] with n hn
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)
  simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hmid

end ProSto.Markov
