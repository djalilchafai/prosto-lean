import ProSto.Brownian.LLIGeometricInterpolation

/-! Source LLIMB: the countable parameter passage θ→1,δ→0 gives the actual
small-time LIL upper bound. No completed probability-space premise is added. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def lliUpperRatio (k : ℕ) : ℝ≥0 := ((k : ℝ≥0)+1)/((k : ℝ≥0)+2)
def lliUpperDelta (k : ℕ) : ℝ := 1/((k : ℝ)+2)

lemma lliUpperRatio_pos (k : ℕ) : 0 < lliUpperRatio k := by
  unfold lliUpperRatio
  positivity
lemma lliUpperRatio_lt_one (k : ℕ) : lliUpperRatio k < 1 := by
  unfold lliUpperRatio
  apply (div_lt_one₀ (by positivity)).mpr
  linarith
lemma lliUpperDelta_pos (k : ℕ) : 0 < lliUpperDelta k := by
  unfold lliUpperDelta
  positivity

lemma lliUpperDelta_tendsto : Tendsto lliUpperDelta atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  change Tendsto (fun k : ℕ => 1/((k : ℝ)+2)) atTop (𝓝 0)
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht

lemma lliUpperRatio_tendsto : Tendsto (fun k => (lliUpperRatio k : ℝ)) atTop (𝓝 1) := by
  have he (k : ℕ) : (lliUpperRatio k : ℝ) = 1-lliUpperDelta k := by
    simp only [lliUpperRatio, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
      NNReal.coe_ofNat, lliUpperDelta]
    field_simp
    ring
  simp_rw [he]
  convert tendsto_const_nhds.sub lliUpperDelta_tendsto using 1
  norm_num

lemma lliUpperCoefficient_tendsto :
    Tendsto (fun k => (2+lliUpperDelta k)/(2*Real.sqrt (lliUpperRatio k : ℝ))) atTop (𝓝 1) := by
  have hs := Real.continuous_sqrt.tendsto 1 |>.comp lliUpperRatio_tendsto
  have hden := (tendsto_const_nhds (x := (2 : ℝ))).mul hs
  have hnum := (tendsto_const_nhds (x := (2 : ℝ))).add lliUpperDelta_tendsto
  convert hnum.div hden (by norm_num : (2 : ℝ)*Real.sqrt 1 ≠ 0) using 1
  · ext k
    rfl
  · norm_num

/-- For every c>1, all sufficiently small positive times obey B_t/h(t)<c,
on one full-measure event. -/
theorem lli_small_time_upper_neighborhood {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, 1 < c → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s : ℝ≥0,
      0 < s → s ≤ ε → B s ω / lliSmallTimeScale s < c := by
  have heach (k : ℕ) := lli_geometric_neighborhood_upper P B hB hm
    (lliUpperRatio k) (lliUpperRatio_pos k) (lliUpperRatio_lt_one k)
    (lliUpperDelta k) (lliUpperDelta_pos k)
  filter_upwards [ae_all_iff.mpr heach] with ω hω
  intro c hc
  obtain ⟨k,hk⟩ := (lliUpperCoefficient_tendsto.eventually (gt_mem_nhds hc)).exists
  obtain ⟨ε,hε,hBound⟩ := hω k
  exact ⟨ε,hε,fun s hs hsε => (hBound s hs hsε).trans_lt hk⟩

/-- Actual small-time upper limsup in the extended reals, avoiding totalized
conditional real limsup conventions. -/
theorem lli_small_time_limsup_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P, Filter.limsup (fun t : ℝ≥0 => ((B t ω / lliSmallTimeScale t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ≥0)) ≤ 1 := by
  filter_upwards [lli_small_time_upper_neighborhood P B hB hm] with ω hω
  apply (Filter.limsup_le_iff (by isBoundedDefault) (by isBoundedDefault)).mpr
  intro y hy
  obtain ⟨c,hc,hcy⟩ := EReal.exists_between_coe_real hy
  have hcreal : (1 : ℝ) < c := by exact_mod_cast hc
  obtain ⟨ε,hε,hBound⟩ := hω c hcreal
  have he0 : ∀ᶠ s : ℝ≥0 in 𝓝 0, s < ε := Iio_mem_nhds hε
  have he : ∀ᶠ s : ℝ≥0 in 𝓝[>] 0, s < ε := he0.filter_mono nhdsWithin_le_nhds
  filter_upwards [he, self_mem_nhdsWithin] with s hs hsp
  exact (show ((B s ω / lliSmallTimeScale s : ℝ) : EReal) < c by
    exact_mod_cast hBound s hsp hs.le).trans hcy
/-- Both source upper estimates, the lower one obtained from the same
upper argument applied to -B. -/
theorem lli_small_time_upper_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P,
      Filter.limsup (fun t : ℝ≥0 => ((B t ω / lliSmallTimeScale t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ≥0)) ≤ 1 ∧
      -1 ≤ Filter.liminf (fun t : ℝ≥0 => ((B t ω / lliSmallTimeScale t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ≥0)) := by
  filter_upwards [lli_small_time_limsup_le_one P B hB hm,
    lli_small_time_upper_neighborhood P (fun t ω => -B t ω) hB.neg (fun t => (hm t).neg)]
    with ω hu hn
  refine ⟨hu, ?_⟩
  apply (Filter.le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mpr
  intro y hy
  obtain ⟨c,hyc,hc⟩ := EReal.exists_between_coe_real hy
  have hc' : (c : EReal) < ((-1 : ℝ) : EReal) := by
    convert hc using 1
    norm_num
  have hcreal : c < (-1 : ℝ) := by exact_mod_cast hc'
  obtain ⟨ε,hε,hBound⟩ := hn (-c) (by linarith)
  have he0 : ∀ᶠ s : ℝ≥0 in 𝓝 0, s < ε := Iio_mem_nhds hε
  have he : ∀ᶠ s : ℝ≥0 in 𝓝[>] 0, s < ε := he0.filter_mono nhdsWithin_le_nhds
  filter_upwards [he,self_mem_nhdsWithin] with s hs hsp
  have hh := hBound s hsp hs.le
  rw [neg_div] at hh
  have hr : c < B s ω / lliSmallTimeScale s := by linarith
  exact hyc.trans (by exact_mod_cast hr)

end ProSto.Brownian
