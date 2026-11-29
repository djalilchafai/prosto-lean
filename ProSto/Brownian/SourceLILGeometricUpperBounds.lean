import ProSto.Brownian.LLISmallTimeUpperBound

/-! The exact index threshold, geometric interpolation and sharp upper LIL constant. -/
open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem source_lil_geometric_bad_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) (δ : ℝ) (hδ : 0 < δ) :
    (∀ n : ℕ, ((θ^n : ℝ≥0) : ℝ) < Real.exp (-1) →
      let r := ((θ^n : ℝ≥0) : ℝ)
      let h := lliSmallTimeScale (θ^n)
      let α := (1+δ)*h/r
      let β := h/2
      P (lliGeometricBadEvent B θ δ n) ≤ ENNReal.ofReal (Real.exp (-α*β)) ∧
      Real.exp (-α*β) = ((n : ℝ)*Real.log (1/(θ : ℝ)))^(-(1+δ))) ∧
    (fun n : ℕ => P.real (lliGeometricBadEvent B θ δ n)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(-(1+δ))) := by
  have hC := lli_geometric_log_constant_pos θ hθ hθ1
  constructor
  · intro n hn
    let r := ((θ^n : ℝ≥0) : ℝ)
    let h := lliSmallTimeScale (θ^n)
    have hr : 0 < r := by dsimp [r]; positivity
    have hlog : 1 < Real.log (1/r) := by
      have hh := Real.log_lt_log hr hn
      rw [Real.log_exp] at hh
      rw [one_div,Real.log_inv]
      change Real.log r < -1 at hh
      linarith
    have hl : 0 < Real.log ((n : ℝ)*Real.log (1/(θ : ℝ))) := by
      rw [← lli_scale_geometric_log]
      exact Real.log_pos hlog
    have hh : 0 < h := lli_scale_geometric_pos θ hθ n hl
    have hm' := lli_brownian_exponential_maximal P B hB hm ((1+δ)*h/r) (h/2)
      (by positivity) (by positivity) (θ^n)
    have hsub : lliGeometricBadEvent B θ δ n ⊆
        {ω | h/2 ≤ pathSupremum (B := lliBrownianDrift B ((1+δ)*h/r)) (θ^n) ω} := by
      intro ω hω
      change h/2 < pathSupremum (B := lliBrownianDrift B ((1+δ)*h/r)) (θ^n) ω at hω
      exact hω.le
    refine ⟨(measure_mono hsub).trans hm',?_⟩
    have hs : h^2 = 2*r*Real.log ((n : ℝ)*Real.log (1/(θ : ℝ))) := lli_scale_geometric_sq θ n hl
    have hbase : 0 < (n : ℝ)*Real.log (1/(θ : ℝ)) := by
      have hn0 : n ≠ 0 := by rintro rfl; simp at hl
      exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) hC
    change Real.exp (-((1+δ)*h/r)*(h/2)) = _
    rw [Real.rpow_def_of_pos hbase]
    congr 1
    field_simp
    nlinarith [hs]
  · apply IsBigO.of_bound (Real.log (1/(θ : ℝ)) ^ (-(1+δ)))
    filter_upwards [lli_geometric_bad_probability P B hB hm θ hθ hθ1 δ hδ] with n hn
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    have hn0 : 0 ≤ (n : ℝ)^(-(1+δ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hC.le) _),
      Real.mul_rpow (Nat.cast_nonneg _) hC.le] at hh
    simp only [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,abs_of_nonneg hn0]
    exact hh.trans_eq (mul_comm _ _)

theorem source_lil_first_borel_cantelli {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P,
      (∃ N : ℕ, ∀ n ≥ N,
        pathSupremum (B := lliBrownianDrift B ((1+δ)*lliSmallTimeScale (θ^n)/((θ^n : ℝ≥0) : ℝ)))
          (θ^n) ω ≤ lliSmallTimeScale (θ^n)/2 ∧
        ∀ s ∈ Icc (θ^(n+1)) (θ^n), B s ω ≤ pathSupremum (B := B) (θ^n) ω ∧
          pathSupremum (B := B) (θ^n) ω ≤ (2+δ)*lliSmallTimeScale (θ^n)/2 ∧
          (2+δ)*lliSmallTimeScale (θ^n)/2 ≤ (2+δ)*lliSmallTimeScale s/(2*Real.sqrt (θ : ℝ))) ∧
      limsup (fun t => ((B t ω/lliSmallTimeScale t : ℝ) : EReal)) (𝓝[>] 0) ≤
        ((2+δ)/(2*Real.sqrt (θ : ℝ)) : ℝ) := by
  filter_upwards [lli_geometric_bad_eventually P B hB hm θ hθ hθ1 δ hδ,
    lli_geometric_horizon_upper P B hB hm θ hθ hθ1 δ hδ,
    lli_geometric_neighborhood_upper P B hB hm θ hθ hθ1 δ hδ,hB.cont] with ω hb hh hn hc
  constructor
  · apply eventually_atTop.mp
    filter_upwards [hb,hh,lli_geometric_log_eventually_pos θ hθ hθ1,eventually_gt_atTop 0]
      with n hbn hhn hl hn0
    refine ⟨le_of_not_gt hbn,?_⟩
    intro s hs
    have hpos : 0 < s := (pow_pos hθ (n+1)).trans_le hs.1
    have hll : 0 < Real.log (Real.log (1/((θ^n : ℝ≥0) : ℝ))) := by rwa [lli_scale_geometric_log]
    have hsc := (lli_scale_geometric_interval_compare θ (θ^n) s hθ (pow_pos hθ n)
      (pow_lt_one₀ hθ.le hθ1 hn0.ne') hpos (by simpa only [pow_succ,mul_comm θ] using hs.1) hs.2 hll).2
    have hK := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) (θ^n))).image hc
    refine ⟨le_csSup hK.bddAbove ⟨s,⟨zero_le,hs.2⟩,rfl⟩,?_,?_⟩
    · apply csSup_le (s := (fun v => B v ω) '' Icc (0 : ℝ≥0) (θ^n)) ⟨_,0,⟨le_rfl,zero_le⟩,rfl⟩
      rintro _ ⟨v,hv,rfl⟩
      exact hhn v hv.2
    · apply (le_div_iff₀ (by positivity : 0 < 2*Real.sqrt (θ : ℝ))).mpr
      have h := mul_le_mul_of_nonneg_left hsc (show 0 ≤ 2+δ by linarith)
      linarith only [h]
  · obtain ⟨ε,hε,he⟩ := hn
    apply Filter.limsup_le_of_le (by isBoundedDefault)
    have heps : ∀ᶠ s : ℝ≥0 in 𝓝[>] 0, s < ε :=
      (show ∀ᶠ s : ℝ≥0 in 𝓝 0, s < ε from Iio_mem_nhds hε).filter_mono nhdsWithin_le_nhds
    filter_upwards [heps,self_mem_nhdsWithin] with s hs hs0
    exact EReal.coe_le_coe_iff.mpr (he s hs0 hs.le)

theorem source_lil_sharp_upper_parameters {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    Tendsto (fun k => (lliUpperRatio k : ℝ)) atTop (𝓝 1) ∧
      Tendsto lliUpperDelta atTop (𝓝 0) ∧
      Tendsto (fun k => (2+lliUpperDelta k)/(2*Real.sqrt (lliUpperRatio k : ℝ))) atTop (𝓝 1) ∧
      ∀ᵐ ω ∂P, limsup (fun t => ((B t ω/lliSmallTimeScale t : ℝ) : EReal)) (𝓝[>] 0) ≤ 1 ∧
        -1 ≤ liminf (fun t => ((B t ω/lliSmallTimeScale t : ℝ) : EReal)) (𝓝[>] 0) :=
  ⟨lliUpperRatio_tendsto,lliUpperDelta_tendsto,lliUpperCoefficient_tendsto,
    lli_small_time_upper_bounds P B hB hm⟩

end ProSto.Brownian
