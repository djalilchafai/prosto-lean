import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The binomial rare-event limit used in `th:ber-poi`, with arbitrary
trial counts r_n (in particular differences of floor(t*n)). The printed
proof first invokes precisely this scalar limit. -/
open Filter Asymptotics
open scoped Topology
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Poisson

theorem sourceRareEvent_probability_zero (r : ℕ → ℕ) (p : ℕ → unitInterval) (a : ℝ)
    (hr : Tendsto r atTop atTop)
    (hm : Tendsto (fun n => (r n : ℝ)*(p n : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun n => (r n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have hi := tendsto_inv_atTop_zero.comp hcast
  have ht := hm.mul hi
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [hcast.eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_def]
  field_simp [ne_of_gt hn]

theorem sourceRareEvent_power_limit (r : ℕ → ℕ) (p : ℕ → unitInterval) (a : ℝ)
    (ha : 0 < a) (hr : Tendsto r atTop atTop)
    (hm : Tendsto (fun n => (r n : ℝ)*(p n : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun n => (1-(p n : ℝ))^(r n)) atTop (𝓝 (Real.exp (-a))) := by
  have hp0 := sourceRareEvent_probability_zero r p a hr hm
  have hpne : ∀ᶠ n in atTop, -(p n : ℝ) ≠ 0 := by
    filter_upwards [hm.eventually (Ioi_mem_nhds ha)] with n hn
    have hpos : 0 < (p n : ℝ) := by
      by_contra h
      have hz : (p n : ℝ)=0 := le_antisymm (le_of_not_gt h) (p n).property.1
      simp [hz] at hn
    exact neg_ne_zero.mpr (ne_of_gt hpos)
  have hz : Tendsto (fun n => -(p n : ℝ)) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hp0.neg, hpne⟩
  have hs := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto_slope_zero.comp hz
  have hratio : Tendsto (fun n => (-(p n : ℝ))⁻¹ * Real.log (1-(p n : ℝ)))
      atTop (𝓝 1) := by simpa [Function.comp_def, sub_eq_add_neg] using hs
  have hprod := hm.neg.mul hratio
  simp only [neg_mul, mul_one] at hprod
  have hlog : Tendsto (fun n => (r n : ℝ)*Real.log (1-(p n : ℝ))) atTop (𝓝 (-a)) := by
    apply hprod.congr'
    filter_upwards [hpne] with n hn
    field_simp [neg_ne_zero.mp hn]
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
  apply hexp.congr'
  filter_upwards [hp0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ)<1))] with n hn
  dsimp only [Function.comp_def]
  rw [Real.exp_natCast_mul, Real.exp_log (sub_pos.mpr hn)]

theorem sourceRareEvent_choose_power_limit (r : ℕ → ℕ) (p : ℕ → unitInterval) (a : ℝ)
    (hr : Tendsto r atTop atTop)
    (hm : Tendsto (fun n => (r n : ℝ)*(p n : ℝ)) atTop (𝓝 a)) (k : ℕ) :
    Tendsto (fun n => ((r n).choose k : ℝ)*(p n : ℝ)^k) atTop (𝓝 (a^k/(k.factorial : ℝ))) := by
  have he : (fun n => ((r n).choose k : ℝ)*(p n : ℝ)^k) ~[atTop]
      (fun n => ((r n : ℝ)*(p n : ℝ))^k/(k.factorial : ℝ)) := by
    calc
      _ ~[atTop] (fun n => ((r n : ℝ)^k/(k.factorial : ℝ))*(p n : ℝ)^k) :=
        ((isEquivalent_choose k).comp_tendsto hr).mul IsEquivalent.refl
      _ ~[atTop] _ := Filter.EventuallyEq.isEquivalent (.of_eq (by ext n; simp only [mul_pow]; ring))
  apply (Asymptotics.IsEquivalent.tendsto_nhds_iff he).mpr
  exact (hm.pow k).div_const _

theorem sourceRareEvent_binomial_atom_limit (r : ℕ → ℕ) (p : ℕ → unitInterval) (a : ℝ)
    (ha : 0 < a) (hr : Tendsto r atTop atTop)
    (hm : Tendsto (fun n => (r n : ℝ)*(p n : ℝ)) atTop (𝓝 a)) (k : ℕ) :
    Tendsto (fun n => ((r n).choose k : ℝ)*(p n : ℝ)^k*(1-(p n : ℝ))^(r n-k))
      atTop (𝓝 (Real.exp (-a)*a^k/(k.factorial : ℝ))) := by
  have hp0 := sourceRareEvent_probability_zero r p a hr hm
  have hp1 : Tendsto (fun n => (1-(p n : ℝ))^k) atTop (𝓝 1) := by
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero, one_pow] using (hc.sub hp0).pow k
  have hq := (sourceRareEvent_power_limit r p a ha hr hm).mul (hp1.inv₀ (by norm_num))
  simp only [inv_one, mul_one] at hq
  have hq' : Tendsto (fun n => (1-(p n : ℝ))^(r n-k)) atTop (𝓝 (Real.exp (-a))) := by
    apply hq.congr'
    filter_upwards [hr.eventually_ge_atTop k,
      hp0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ)<1))] with n hn hp
    rw [pow_sub₀ _ (ne_of_gt (sub_pos.mpr hp)) hn]
  have h := (sourceRareEvent_choose_power_limit r p a hr hm k).mul hq'
  convert h using 1
  ring

end ProSto.Poisson
