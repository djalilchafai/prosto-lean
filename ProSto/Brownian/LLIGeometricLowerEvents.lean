import ProSto.Brownian.LLIGaussianLogTailDivergence
import ProSto.Brownian.LLIGeometricBorelCantelli
import ProSto.Brownian.LLIAntitoneIncrementIndependence
import ProSto.Brownian.GaussianScaledLaw

/-! Source LLIMB lower proof: actual independent increments on disjoint
decreasing geometric intervals, their exact Gaussian tail probabilities,
and their divergent sum before second Borel--Cantelli. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def lliGeometricLowerExponent (θ : ℝ≥0) : ℝ :=
  (1-Real.sqrt (θ : ℝ))^2/(1-(θ : ℝ))

def lliGeometricLowerEvent {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (θ : ℝ≥0) (n : ℕ) : Set Ω :=
  {ω | (1-Real.sqrt (θ : ℝ))*lliSmallTimeScale (θ^n) ≤ B (θ^n) ω-B (θ^(n+1)) ω}

lemma lli_geometric_lower_exponent_bounds (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) :
    0 < lliGeometricLowerExponent θ ∧ lliGeometricLowerExponent θ < 1 := by
  have hs : 0 < Real.sqrt (θ : ℝ) := Real.sqrt_pos.mpr hθ
  have hs1 : Real.sqrt (θ : ℝ) < 1 := by
    have ht : (θ : ℝ) < 1 := hθ1
    have hh : (Real.sqrt (θ : ℝ))^2 = (θ : ℝ) := Real.sq_sqrt θ.property
    nlinarith [Real.sqrt_nonneg (θ : ℝ)]
  have hsq : (Real.sqrt (θ : ℝ))^2 = (θ : ℝ) := Real.sq_sqrt θ.property
  have hden : 0 < 1-(θ : ℝ) := sub_pos.mpr (show (θ : ℝ) < 1 from hθ1)
  unfold lliGeometricLowerExponent
  refine ⟨div_pos (sq_pos_of_pos (sub_pos.mpr hs1)) hden, ?_⟩
  apply (div_lt_one₀ hden).mpr
  nlinarith

lemma lli_geometric_variance_pos (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) (n : ℕ) :
    0 < θ^n-θ^(n+1) := by
  apply tsub_pos_iff_lt.mpr
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos hθ n) hθ1

lemma lli_geometric_variance_coe (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) (n : ℕ) :
    ((θ^n-θ^(n+1) : ℝ≥0) : ℝ) = ((θ^n : ℝ≥0) : ℝ)*(1-(θ : ℝ)) := by
  have hle : θ^(n+1) ≤ θ^n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hθ1.le
  rw [NNReal.coe_sub hle, NNReal.coe_pow, NNReal.coe_pow, pow_succ]
  ring

lemma lli_geometric_lower_threshold (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) (n : ℕ)
    (hl : 0 < Real.log ((n : ℝ)*Real.log (1/(θ : ℝ)))) :
    Real.sqrt (((θ^n-θ^(n+1) : ℝ≥0) : ℝ)) *
      lliGaussianLogRadius (Real.log (1/(θ : ℝ))) (lliGeometricLowerExponent θ) n =
      (1-Real.sqrt (θ : ℝ))*lliSmallTimeScale (θ^n) := by
  have hq := lli_geometric_lower_exponent_bounds θ hθ hθ1
  have hθs : Real.sqrt (θ : ℝ) < 1 := by
    have ht : (θ : ℝ) < 1 := hθ1
    have hh : (Real.sqrt (θ : ℝ))^2 = (θ : ℝ) := Real.sq_sqrt θ.property
    nlinarith [Real.sqrt_nonneg (θ : ℝ)]
  have hq0 : 0 < lliGeometricLowerExponent θ := hq.1
  have hR : (lliGaussianLogRadius (Real.log (1/(θ : ℝ))) (lliGeometricLowerExponent θ) n)^2 =
      2*lliGeometricLowerExponent θ*Real.log ((n : ℝ)*Real.log (1/(θ : ℝ))) :=
    Real.sq_sqrt (by positivity)
  have hH := lli_scale_geometric_sq θ n hl
  have hV := lli_geometric_variance_coe θ hθ hθ1 n
  have hden : 1-(θ : ℝ) ≠ 0 := (sub_pos.mpr (show (θ : ℝ) < 1 from hθ1)).ne'
  have hsq : (Real.sqrt (((θ^n-θ^(n+1) : ℝ≥0) : ℝ)) *
        lliGaussianLogRadius (Real.log (1/(θ : ℝ))) (lliGeometricLowerExponent θ) n)^2 =
      ((1-Real.sqrt (θ : ℝ))*lliSmallTimeScale (θ^n))^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _), hR, hH, hV]
    unfold lliGeometricLowerExponent
    field_simp
  have hL : 0 ≤ Real.sqrt (((θ^n-θ^(n+1) : ℝ≥0) : ℝ)) *
      lliGaussianLogRadius (Real.log (1/(θ : ℝ))) (lliGeometricLowerExponent θ) n :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hR' : 0 ≤ (1-Real.sqrt (θ : ℝ))*lliSmallTimeScale (θ^n) :=
    mul_nonneg (sub_nonneg.mpr hθs.le) (Real.sqrt_nonneg _)
  nlinarith

lemma lli_geometric_lower_event_measurable {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (θ : ℝ≥0) (n : ℕ) :
    MeasurableSet (lliGeometricLowerEvent B θ n) :=
  measurableSet_le measurable_const ((hm _).sub (hm _))

lemma lli_geometric_lower_event_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (_hm : ∀ t, Measurable (B t))
    (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∀ᶠ n : ℕ in atTop, P (lliGeometricLowerEvent B θ n) =
      (gaussianReal 0 1) (Ici (lliGaussianLogRadius (Real.log (1/(θ : ℝ)))
        (lliGeometricLowerExponent θ) n)) := by
  filter_upwards [lli_geometric_log_eventually_pos θ hθ hθ1] with n hl
  let v : ℝ≥0 := θ^n-θ^(n+1)
  let c : ℝ := (1-Real.sqrt (θ : ℝ))*lliSmallTimeScale (θ^n)
  let r := lliGaussianLogRadius (Real.log (1/(θ : ℝ))) (lliGeometricLowerExponent θ) n
  have hv : 0 < v := lli_geometric_variance_pos θ hθ hθ1 n
  have hle : θ^(n+1) ≤ θ^n := (tsub_pos_iff_lt.mp hv).le
  have hdist : nndist (((θ^n : ℝ≥0) : ℝ)) (((θ^(n+1) : ℝ≥0) : ℝ)) = v := by
    apply NNReal.eq
    simp only [coe_nndist, Real.dist_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle)), NNReal.coe_sub hle]
  have hL : HasLaw (fun ω => B (θ^n) ω-B (θ^(n+1)) ω) (gaussianReal 0 v) P := by
    have hh := hB.toIsPreBrownianReal.hasLaw_sub (θ^n) (θ^(n+1))
    convert hh using 1
    congr 1
    exact hdist.symm
  have hS := sqrt_mul_standard_gaussian_hasLaw (gaussianReal 0 1) id HasLaw.id (v : ℝ) v.property
  rw [Real.toNNReal_coe] at hS
  have hthreshold : Real.sqrt (v : ℝ)*r = c := lli_geometric_lower_threshold θ hθ hθ1 n hl
  have hset : {x : ℝ | c ≤ Real.sqrt (v : ℝ)*x} = Ici r := by
    ext x
    change (c ≤ Real.sqrt (v : ℝ)*x) ↔ r ≤ x
    rw [← hthreshold]
    exact mul_le_mul_iff_right₀ (show (0 : ℝ) < Real.sqrt (v : ℝ) from Real.sqrt_pos.mpr hv)
  have hLP := hL.measure_eq (measurableSet_Ici (a := c))
  have hSP := hS.measure_eq (measurableSet_Ici (a := c))
  simp only [id_eq] at hSP
  rw [hset] at hSP
  exact hLP.trans hSP.symm

/-- Independence comes from reversing finite ordered increment families. -/
theorem lli_geometric_lower_events_independent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) :
    iIndepSet (lliGeometricLowerEvent B θ) P := by
  have ht : Antitone (fun n : ℕ => θ^n) := antitone_nat_of_succ_le (fun n => by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hθ1.le)
  have hi := lli_antitone_increments_independent hB.toIsPreBrownianReal.hasIndepIncrements _ ht
  apply (iIndepSet_iff_meas_biInter (lli_geometric_lower_event_measurable B hm θ)).mpr
  intro s
  exact hi.meas_biInter (fun i _ => MeasurableSpace.measurableSet_comap.mpr
    ⟨Ici ((1-Real.sqrt (θ : ℝ))*lliSmallTimeScale (θ^i)), measurableSet_Ici, rfl⟩)

/-- Divergence for the ACTUAL Brownian source increment events. -/
theorem lli_geometric_lower_events_tsum_eq_top {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) :
    (∑' n : ℕ, P (lliGeometricLowerEvent B θ n)) = ∞ := by
  have hC := lli_geometric_log_constant_pos θ hθ hθ1
  have hq := lli_geometric_lower_exponent_bounds θ hθ hθ1
  apply lli_tsum_eq_top_of_eventual_power_lower (Real.log (1/(θ : ℝ)))
    lliGaussianTailConstant ((lliGeometricLowerExponent θ+1)/2) hC lliGaussianTailConstant_pos
    (by linarith) _ (fun _ => measure_ne_top _ _)
  filter_upwards [lli_geometric_lower_event_probability P B hB hm θ hθ hθ1,
    lli_gaussian_log_tail_power_lower (Real.log (1/(θ : ℝ))) (lliGeometricLowerExponent θ) hC hq.1 hq.2]
    with n hn hl
  rw [hn]
  exact hl
/-- The second source Borel--Cantelli conclusion for the actual increments. -/
theorem lli_geometric_lower_events_frequently {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
      (1-Real.sqrt (θ : ℝ))*lliSmallTimeScale (θ^n) ≤ B (θ^n) ω-B (θ^(n+1)) ω := by
  have hE := lli_geometric_lower_event_measurable B hm θ
  have hI := lli_geometric_lower_events_independent P B hB hm θ hθ hθ1
  have hsum := lli_geometric_lower_events_tsum_eq_top P B hB hm θ hθ hθ1
  have hprob := measure_limsup_eq_one hE hI hsum
  have hmeas := MeasurableSet.measurableSet_limsup hE
  have hae : ∀ᵐ ω ∂P, ω ∈ Filter.limsup (lliGeometricLowerEvent B θ) atTop := by
    rw [ae_iff]
    change P (Filter.limsup (lliGeometricLowerEvent B θ) atTop)ᶜ = 0
    rw [measure_compl hmeas (measure_ne_top _ _), hprob]
    simp
  filter_upwards [hae] with ω hω
  exact Filter.mem_limsup_iff_frequently_mem.mp hω

end ProSto.Brownian
