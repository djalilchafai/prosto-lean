import ProSto.Brownian.LLISmallTimeLowerBound
import ProSto.Brownian.SourceLILMillsRatio

/-! The Gaussian threshold computation and both strict lower bounds in the LIL proof. -/
open MeasureTheory ProbabilityTheory Set Filter ProSto.Gaussian
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem source_lil_geometric_lower_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) :
    let C := Real.log (1/(θ : ℝ))
    let q := (1-Real.sqrt (θ : ℝ))^2/(1-(θ : ℝ))
    let A := lliGeometricLowerEvent B θ
    let r := fun n : ℕ => (1-Real.sqrt (θ : ℝ))*lliSmallTimeScale (θ^n)/
      ((θ : ℝ)^((n : ℝ)/2)*Real.sqrt (1-(θ : ℝ)))
    (∀ᶠ n : ℕ in atTop, (r n)^2 = 2*q*Real.log ((n : ℝ)*C) ∧
      P.real (A n) = 1-cdf (gaussianReal 0 1) (r n) ∧
      Real.exp (-(r n)^2/2)/(2*Real.sqrt (2*Real.pi)*r n) ≤ P.real (A n) ∧
      Real.exp (-(r n)^2/2)/(2*Real.sqrt (2*Real.pi)*r n) =
        ((n : ℝ)*C)^(-q)/(2*Real.sqrt (2*Real.pi)*r n)) ∧
      q < 1 ∧ iIndepSet A P ∧ (∑' n : ℕ, P (A (n+1))) = ∞ := by
  dsimp only
  let C := Real.log (1/(θ : ℝ))
  let q := lliGeometricLowerExponent θ
  have hC : 0 < C := lli_geometric_log_constant_pos θ hθ hθ1
  obtain ⟨hq,hq1⟩ := lli_geometric_lower_exponent_bounds θ hθ hθ1
  have hsplit (n : ℕ) : Real.sqrt (((θ^n-θ^(n+1) : ℝ≥0) : ℝ)) =
      (θ : ℝ)^((n : ℝ)/2) * Real.sqrt (1-(θ : ℝ)) := by
    rw [lli_geometric_variance_coe θ hθ hθ1 n, NNReal.coe_pow, Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow ((θ : ℝ)^n)]
    congr 1
    rw [show (n : ℝ)/2 = (n : ℝ)*(1/2) by ring]
    exact (Real.rpow_natCast_mul θ.property n (1/2)).symm
  have hsum := lli_geometric_lower_events_tsum_eq_top P B hB hm θ hθ hθ1
  have htail : (∑' n : ℕ, P (lliGeometricLowerEvent B θ (n+1))) = ∞ := by
    rw [tsum_eq_zero_add' CompleteLattice.summable] at hsum
    simpa [ENNReal.add_eq_top,measure_ne_top] using hsum
  refine ⟨?_,hq1,lli_geometric_lower_events_independent P B hB hm θ hθ hθ1,htail⟩
  filter_upwards [lli_geometric_log_eventually_pos θ hθ hθ1,
    lli_geometric_lower_event_probability P B hB hm θ hθ hθ1,
    (lliGaussianLogRadius_tendsto C q hC hq).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with n hl hprob hr hn
  let R := lliGaussianLogRadius C q n
  have hv := lli_geometric_variance_pos θ hθ hθ1 n
  have hden : 0 < (θ : ℝ)^((n : ℝ)/2)*Real.sqrt (1-(θ : ℝ)) := by
    rw [← hsplit]
    exact Real.sqrt_pos.mpr hv
  have hR : (1-Real.sqrt (θ : ℝ))*lliSmallTimeScale (θ^n)/
      ((θ : ℝ)^((n : ℝ)/2)*Real.sqrt (1-(θ : ℝ))) = R :=
    (div_eq_iff hden.ne').mpr (by rw [← hsplit,mul_comm R]; exact (lli_geometric_lower_threshold θ hθ hθ1 n hl).symm)
  rw [hR]
  have hsq : R^2 = 2*q*Real.log ((n : ℝ)*C) := Real.sq_sqrt (by positivity)
  have hbase := mul_pos (Nat.cast_pos.mpr hn) hC
  have hexp : Real.exp (-R^2/2) = ((n : ℝ)*C)^(-q) := by
    rw [hsq,Real.rpow_def_of_pos hbase]
    congr 1
    ring
  have hc := probReal_add_probReal_compl (μ := gaussianReal 0 1) (s := Iic R) measurableSet_Iic
  rw [compl_Iic,← cdf_eq_real (gaussianReal 0 1) R,gaussianMaximumGumbelTail_real] at hc
  have hp : P.real (lliGeometricLowerEvent B θ n) = gaussianMaximumGumbelTail R := by
    rw [measureReal_def,hprob,← gaussianMaximumGumbelTail_real R,measureReal_def]
    congr 1
    let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
    exact measure_congr Ioi_ae_eq_Ici.symm
  have hpdf := lli_gaussian_mills_lower_half R hr
  refine ⟨hsq,by linarith,?_,?_⟩
  · rw [hp]
    change _ ≤ ∫ u in Ioi R, gaussianPDFReal 0 1 u
    convert hpdf using 1
    unfold gaussianPDFReal
    simp only [NNReal.coe_one,sub_zero,mul_one]
    ring
  · rw [hexp]
    rfl

theorem source_lil_second_borel_cantelli {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
      (1-Real.sqrt (θ : ℝ))*lliSmallTimeScale (θ^n) ≤ B (θ^n) ω-B (θ^(n+1)) ω :=
  lli_geometric_lower_events_frequently P B hB hm θ hθ hθ1

theorem source_lil_geometric_strict_excursions {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∀ᵐ ω ∂P,
      (∀ᶠ n : ℕ in atTop, -2*lliSmallTimeScale (θ^(n+1)) < B (θ^(n+1)) ω ∧
        -4*Real.sqrt (θ : ℝ)*lliSmallTimeScale (θ^n) ≤ -2*lliSmallTimeScale (θ^(n+1))) ∧
      (∃ᶠ n : ℕ in atTop, (1-5*Real.sqrt (θ : ℝ))*lliSmallTimeScale (θ^n) < B (θ^n) ω) ∧
      ((1-5*Real.sqrt (θ : ℝ) : ℝ) : EReal) ≤
        limsup (fun t => ((B t ω/lliSmallTimeScale t : ℝ) : EReal)) (𝓝[>] 0) ∧
      (1 : EReal) ≤ limsup (fun t => ((B t ω/lliSmallTimeScale t : ℝ) : EReal)) (𝓝[>] 0) := by
  filter_upwards [source_lil_second_borel_cantelli P B hB hm θ hθ hθ1,
    lli_small_time_upper_neighborhood P (fun t ω => -B t ω) hB.neg (fun t => (hm t).neg),
    lli_small_time_limsup_ge_one P B hB hm] with ω hfreq hneg hlim
  obtain ⟨ε,hε,hN⟩ := hneg 2 (by norm_num)
  have hpow : Tendsto (fun n : ℕ => θ^(n+1)) atTop (𝓝 0) := by
    simpa only [pow_succ,zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1).mul_const θ
  have hb : ∀ᶠ n : ℕ in atTop, -2*lliSmallTimeScale (θ^(n+1)) < B (θ^(n+1)) ω ∧
      -4*Real.sqrt (θ : ℝ)*lliSmallTimeScale (θ^n) ≤ -2*lliSmallTimeScale (θ^(n+1)) := by
    filter_upwards [hpow.eventually (Iio_mem_nhds hε),lli_geometric_scale_next_le θ hθ hθ1,
      (tendsto_add_atTop_nat 1).eventually (lli_geometric_log_eventually_pos θ hθ hθ1)] with n ht hs hl
    have h := hN (θ^(n+1)) (pow_pos hθ _) ht.le
    rw [div_lt_iff₀ (lli_scale_geometric_pos θ hθ (n+1) hl)] at h
    exact ⟨by linarith,by linarith⟩
  have hf : ∃ᶠ n : ℕ in atTop, (1-5*Real.sqrt (θ : ℝ))*lliSmallTimeScale (θ^n) < B (θ^n) ω := by
    apply (hfreq.and_eventually hb).mono
    rintro n ⟨h1,h2,h3⟩
    linarith
  have hgrid := hf.and_eventually (lli_geometric_log_eventually_pos θ hθ hθ1)
  have ht : Tendsto (fun n : ℕ => θ^n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1,
      Eventually.of_forall (fun n => pow_pos hθ n)⟩
  refine ⟨hb,hf,?_,hlim⟩
  apply Filter.le_limsup_of_frequently_le
  apply ht.frequently
  apply hgrid.mono
  intro n hn
  exact EReal.coe_le_coe_iff.mpr ((lt_div_iff₀ (lli_scale_geometric_pos θ hθ n hn.2)).mpr hn.1).le
  isBoundedDefault

end ProSto.Brownian
