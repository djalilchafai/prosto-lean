import ProSto.Basics.StableUniversalityLacunaryRareScales
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Actual no-large-atom and single-positive-atom limiting probabilities at
lacunary sample sizes. These elementary numeric limits are not assumptions
about a distributional limit of the original sums. -/
open Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

lemma stableUniversalitySampleSize_ge_sixteen (k : ℕ) : 16≤stableUniversalitySampleSize k := by
  change 16^1≤16^(2^k)
  apply Nat.pow_le_pow_right (by norm_num)
  exact Nat.one_le_pow k 2 (by norm_num)

lemma stableUniversalityTail_eq_inv_sample (k : ℕ) :
    stableUniversalityTail k=(stableUniversalitySampleSize k : ℝ)⁻¹ := by
  have h := stableUniversalitySampleSize_tail k
  have hn : (stableUniversalitySampleSize k : ℝ)≠0 := by exact_mod_cast (stableUniversalitySampleSize_pos k).ne'
  rw [←one_div]
  apply (eq_div_iff hn).mpr
  simpa [mul_comm] using h

lemma stableUniversalityTail_lt_one (k : ℕ) : stableUniversalityTail k<1 := by
  rw [stableUniversalityTail_eq_inv_sample]
  have hn : (1 : ℝ)<stableUniversalitySampleSize k := by
    have h := stableUniversalitySampleSize_ge_sixteen k
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (1 : ℕ)<16) h)
  exact inv_lt_one_of_one_lt₀ hn

lemma stableUniversality_no_large_power_limit :
    Tendsto (fun k => (1-stableUniversalityTail k)^(stableUniversalitySampleSize k)) atTop
      (𝓝 (Real.exp (-1))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-1)).comp stableUniversalitySampleSize_tendsto
  simpa only [stableUniversalityTail_eq_inv_sample,one_div,neg_div,one_div,sub_eq_add_neg,Function.comp_def] using h

lemma stableUniversality_no_large_pred_power_limit :
    Tendsto (fun k => (1-stableUniversalityTail k)^(stableUniversalitySampleSize k-1)) atTop
      (𝓝 (Real.exp (-1))) := by
  have hd : Tendsto (fun k => 1-stableUniversalityTail k) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub stableUniversalityTail_tendsto_zero
  have h := stableUniversality_no_large_power_limit.div hd (by norm_num : (1 : ℝ)≠0)
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [] with k
  have hn : stableUniversalitySampleSize k-1+1=stableUniversalitySampleSize k :=
    Nat.sub_add_cancel (stableUniversalitySampleSize_pos k)
  change (1-stableUniversalityTail k)^(stableUniversalitySampleSize k)/(1-stableUniversalityTail k)=_
  have hp : (1-stableUniversalityTail k)^stableUniversalitySampleSize k=
      (1-stableUniversalityTail k)^(stableUniversalitySampleSize k-1)*(1-stableUniversalityTail k) := by
    rw [←pow_succ,hn]
  rw [hp,mul_div_cancel_right₀ _ (sub_ne_zero.mpr (stableUniversalityTail_lt_one k).ne')]

lemma stableUniversality_one_positive_probability_limit :
    Tendsto (fun k => (stableUniversalitySampleSize k : ℝ)*(stableUniversalityWeight k/2)*
      (1-stableUniversalityTail k)^(stableUniversalitySampleSize k-1)) atTop (𝓝 (Real.exp (-1)/2)) := by
  have h := (stableUniversalitySampleSize_weight_tendsto.div_const 2).mul
    stableUniversality_no_large_pred_power_limit
  convert h using 1
  · funext k
    change (stableUniversalitySampleSize k : ℝ)*(stableUniversalityWeight k/2)*
      (1-stableUniversalityTail k)^(stableUniversalitySampleSize k-1)=
      ((stableUniversalitySampleSize k : ℝ)*stableUniversalityWeight k/2)*
      (1-stableUniversalityTail k)^(stableUniversalitySampleSize k-1)
    ring
  · ring

end ProSto.Basics
