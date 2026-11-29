import ProSto.Brownian.LLISmallTimeUpperBound
import ProSto.Brownian.LLIGeometricLowerEvents
import ProSto.Brownian.LLIGeometricScaleRatio

/-! Source LLIMB lower small-time bound: add the previous value to each
independent increment excursion, use the universal next-scale constant,
and let a countable family of geometric ratios tend to zero. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

/-- The actual source lower excursions, with an explicit universal constant5. -/
theorem lli_geometric_value_frequently {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
      1-5*Real.sqrt (θ : ℝ) ≤ B (θ^n) ω/lliSmallTimeScale (θ^n) := by
  filter_upwards [lli_geometric_lower_events_frequently P B hB hm θ hθ hθ1,
    lli_small_time_upper_neighborhood P (fun t ω => -B t ω) hB.neg (fun t => (hm t).neg)]
    with ω hFreq hNeg
  obtain ⟨ε,hε,hNegBound⟩ := hNeg 2 (by norm_num)
  have hpow : Tendsto (fun n : ℕ => θ^(n+1)) atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1).mul_const θ
    simpa only [pow_succ, zero_mul] using hh
  have htime : ∀ᶠ n : ℕ in atTop, θ^(n+1) < ε := hpow.eventually (Iio_mem_nhds hε)
  have hlog := lli_geometric_log_eventually_pos θ hθ hθ1
  have hnextlog := (tendsto_add_atTop_nat 1).eventually hlog
  have hbounds := htime.and ((lli_geometric_scale_next_le θ hθ hθ1).and (hlog.and hnextlog))
  apply (hFreq.and_eventually hbounds).mono
  intro n hn
  obtain ⟨hInc,ht,hScale,hLog,hNextLog⟩ := hn
  have hp := lli_scale_geometric_pos θ hθ n hLog
  have hpnext := lli_scale_geometric_pos θ hθ (n+1) hNextLog
  have hN := hNegBound (θ^(n+1)) (pow_pos hθ _) ht.le
  rw [div_lt_iff₀ hpnext] at hN
  apply (le_div_iff₀ hp).mpr
  nlinarith

def lliLowerRatio (k : ℕ) : ℝ≥0 := 1/((k : ℝ≥0)+2)

lemma lliLowerRatio_pos (k : ℕ) : 0 < lliLowerRatio k := by
  unfold lliLowerRatio
  positivity
lemma lliLowerRatio_lt_one (k : ℕ) : lliLowerRatio k < 1 := by
  unfold lliLowerRatio
  apply (div_lt_one₀ (by positivity)).mpr
  linarith

lemma lliLowerRatio_tendsto : Tendsto (fun k => (lliLowerRatio k : ℝ)) atTop (𝓝 0) := by
  have he : (fun k => (lliLowerRatio k : ℝ)) = lliUpperDelta := by
    funext k
    simp only [lliLowerRatio, lliUpperDelta, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat]
  rw [he]
  exact lliUpperDelta_tendsto

lemma lliLowerCoefficient_tendsto :
    Tendsto (fun k => 1-5*Real.sqrt (lliLowerRatio k : ℝ)) atTop (𝓝 1) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp lliLowerRatio_tendsto
  have hm := (tendsto_const_nhds (x := (5 : ℝ))).mul hs
  convert (tendsto_const_nhds (x := (1 : ℝ))).sub hm using 1
  · ext k
    rfl
  · norm_num

/-- The source small-time lower limsup bound, with actual Brownian events
and both Borel--Cantelli directions already derived. -/
theorem lli_small_time_limsup_ge_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P, (1 : EReal) ≤ Filter.limsup
      (fun t : ℝ≥0 => ((B t ω/lliSmallTimeScale t : ℝ) : EReal)) (𝓝[>] (0 : ℝ≥0)) := by
  have heach (k : ℕ) := lli_geometric_value_frequently P B hB hm (lliLowerRatio k)
    (lliLowerRatio_pos k) (lliLowerRatio_lt_one k)
  filter_upwards [ae_all_iff.mpr heach] with ω hω
  apply (Filter.le_limsup_iff (by isBoundedDefault) (by isBoundedDefault)).mpr
  intro y hy
  obtain ⟨c,hyc,hc⟩ := EReal.exists_between_coe_real hy
  have hcreal : c < (1 : ℝ) := by exact_mod_cast hc
  obtain ⟨k,hk⟩ := (lliLowerCoefficient_tendsto.eventually (lt_mem_nhds hcreal)).exists
  have ht : Tendsto (fun n : ℕ => (lliLowerRatio k)^n) atTop (𝓝[>] (0 : ℝ≥0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (lliLowerRatio_pos k).le (lliLowerRatio_lt_one k),
      Eventually.of_forall (fun n => pow_pos (lliLowerRatio_pos k) n)⟩
  have hf := ht.frequently (p := fun s : ℝ≥0 =>
    1-5*Real.sqrt (lliLowerRatio k : ℝ) ≤ B s ω/lliSmallTimeScale s) (hω k)
  apply hf.mono
  intro s hs
  exact hyc.trans (by exact_mod_cast hk.trans_le hs)
end ProSto.Brownian
