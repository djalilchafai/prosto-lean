import ProSto.Brownian.LLISmallTimeStandard

/-! The deterministic implication used by regbm: a small-time LIL limsup of
one excludes a local square-root bound at that fixed point. -/
open Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def lliLogFactor (t : ℝ≥0) : ℝ :=
  Real.sqrt (2*Real.log (Real.log (1/(t:ℝ))))

theorem lli_log_factor_tendsto : Tendsto lliLogFactor (𝓝[>] (0:ℝ≥0)) atTop := by
  have ht : Tendsto (fun t : ℝ≥0=>(t⁻¹:ℝ≥0)) (𝓝[>] (0:ℝ≥0)) atTop :=
    tendsto_inv_nhdsGT_zero
  have hc : Tendsto (fun t : ℝ≥0=>((t⁻¹:ℝ≥0):ℝ)) (𝓝[>] (0:ℝ≥0)) atTop :=
    NNReal.tendsto_coe_atTop.mpr ht
  have hl := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hc)
  change Tendsto (fun t : ℝ≥0=>Real.sqrt (2*Real.log (Real.log (1/(t:ℝ))))) _ _
  simpa only [NNReal.coe_inv,one_div,Function.comp_def] using
    Real.tendsto_sqrt_atTop.comp (hl.const_mul_atTop (by norm_num : (0:ℝ)<2))

theorem lli_scale_factorization (t : ℝ≥0) :
    lliSmallTimeScale t = Real.sqrt (t:ℝ)*lliLogFactor t := by
  unfold lliSmallTimeScale lliLogFactor
  calc
    _ = Real.sqrt ((t:ℝ)*(2*Real.log (Real.log (1/(t:ℝ))))) := by congr 1; ring
    _ = _ := Real.sqrt_mul t.property _

theorem lli_limsup_excludes_local_half_bound (f : ℝ≥0→ℝ)
    (h : limsup (fun t=>((f t/lliSmallTimeScale t:ℝ):EReal))
      (𝓝[>] (0:ℝ≥0)) = 1) :
    ¬∃(ε:ℝ≥0)(c:ℝ), 0<ε ∧ ∀t:ℝ≥0,0<t→t≤ε→f t≤c*Real.sqrt (t:ℝ) := by
  rintro ⟨ε,c,hε,hc⟩
  have hv := lli_log_factor_tendsto.const_div_atTop c
  have he : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, c/lliLogFactor t < (1:ℝ)/2 :=
    hv.eventually (Iio_mem_nhds (by norm_num))
  have hp : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0,0<lliLogFactor t :=
    lli_log_factor_tendsto.eventually (eventually_gt_atTop 0)
  have hε0 : ∀ᶠ t : ℝ≥0 in 𝓝 0,t<ε := Iio_mem_nhds hε
  have hb : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0,
      ((f t/lliSmallTimeScale t:ℝ):EReal) ≤ (((1:ℝ)/2:ℝ):EReal) := by
    filter_upwards [he,hp,hε0.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t he hp ht htp
    have hs : 0<Real.sqrt (t:ℝ) := Real.sqrt_pos.mpr htp
    have hscale : 0<lliSmallTimeScale t := by rw [lli_scale_factorization];positivity
    have hbound := div_le_div_of_nonneg_right (hc t htp ht.le) hscale.le
    rw [lli_scale_factorization] at hbound
    have hid : c*Real.sqrt (t:ℝ)/(Real.sqrt (t:ℝ)*lliLogFactor t) = c/lliLogFactor t := by
      rw [mul_comm c, mul_div_mul_left _ _ hs.ne']
    rw [hid] at hbound
    rw [lli_scale_factorization]
    exact_mod_cast (hbound.trans_lt he).le
  have hh := Filter.limsup_le_limsup hb
  rw [h,Filter.limsup_const] at hh
  have hhR : (1:ℝ) ≤ (1:ℝ)/2 := by exact_mod_cast hh
  linarith
end ProSto.Brownian
