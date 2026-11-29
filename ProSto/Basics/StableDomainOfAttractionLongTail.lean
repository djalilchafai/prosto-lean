import ProSto.Basics.StableDomainOfAttractionActualTailLimits

/-! Fixed additive shifts do not change an actual regularly varying
tail asymptotically. This permits integer-quantile normalizations for
arbitrary original laws, including discontinuous laws with atoms. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_tail_add_one_ratio (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) :
    Tendsto (fun x : ℝ => stableDomainAbsoluteTail μ (x+1)/stableDomainAbsoluteTail μ x)
      atTop (𝓝 1) := by
  let r : ℕ → ℝ := fun m => 1+1/((m : ℝ)+1)
  have hr (m : ℕ) : 1 < r m := by
    have hq : 0 < 1/((m : ℝ)+1) := by positivity
    dsimp [r]
    linarith
  have hrconv : Tendsto r atTop (𝓝 1) := by
    have hh : Tendsto (fun m : ℕ => 1/((m : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa only [r,add_zero] using hh.const_add 1
  have hpow : Tendsto (fun m => (r m)^(-α)) atTop (𝓝 1) := by
    have hh := (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp hrconv
    simpa only [Function.comp_def,one_rpow] using hh
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨m,hm⟩ := (hpow.eventually (eventually_gt_nhds (show 1-η < (1 : ℝ) by linarith))).exists
  have hlim := h.regular_variation (r m) (lt_trans (by norm_num) (hr m))
  filter_upwards [eventually_ge_atTop (1/(r m-1)),
    hlim.eventually (eventually_gt_nhds hm)] with x hx hlow
  have hpos := stableDomainAbsoluteTail_pos μ h x
  have hle : x+1 ≤ r m*x := by
    have hh := (div_le_iff₀ (sub_pos.mpr (hr m))).mp hx
    nlinarith
  have hupper : stableDomainAbsoluteTail μ (x+1)/stableDomainAbsoluteTail μ x ≤ 1 := by
    apply (div_le_one hpos).mpr
    exact stableDomainAbsoluteTail_antitone μ (by linarith : x ≤ x+1)
  have hlower : stableDomainAbsoluteTail μ (r m*x)/stableDomainAbsoluteTail μ x ≤
      stableDomainAbsoluteTail μ (x+1)/stableDomainAbsoluteTail μ x :=
    div_le_div_of_nonneg_right (stableDomainAbsoluteTail_antitone μ hle) hpos.le
  rw [Real.dist_eq,abs_of_nonpos (by linarith :
    stableDomainAbsoluteTail μ (x+1)/stableDomainAbsoluteTail μ x-1 ≤ 0)]
  linarith

end ProSto.Basics
