import ProSto.Brownian.SourceBrownianSharpIntervalHolder

/-! The fourth-moment construction, higher exponent thresholds, the exact
rational-time indistinguishability argument, and use of the LIL. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

/-- Gaussianity and covariance persist for the actual fourth-moment continuous
modification, and the admissible thresholds of the higher even orders tend to one half. -/
theorem brownian_source_higher_even_versions :
    let P := preBrownianNormalProduct
    let B := brownianSourceJuxtaposition
    let Y := brownianSourceScalarModel
    SourceKolmogorovModification P B Y 4 1 ∧ IsBrownianReal Y P ∧
      IsGaussianProcess Y P ∧ (∀ s t, covariance (Y s) (Y t) P = covariance (B s) (B t) P) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ γ : ℝ, 0<γ → γ<1/4 → ∃ C : ℝ≥0,
        ∀ s t : ℝ≥0, s ≤ T → t ≤ T → edist (Y s ω) (Y t ω) ≤ C*edist s t^γ) ∧
      (∀ n : ℕ, 2 ≤ n → ∃ Z : ℝ≥0 → PreBrownianNormalSample → ℝ,
        SourceKolmogorovModification P B Z (2*(n:ℝ)) ((n:ℝ)-1)) ∧
      Tendsto (fun n : ℕ => ((n:ℝ)-1)/(2*(n:ℝ))) atTop (𝓝 (1/2:ℝ)) := by
  have hY := brownianSourceScalarModel_isBrownian
  refine ⟨brownianSourceScalarModel_modification,hY,hY.toIsPreBrownianReal.isGaussianProcess,
    fun s t => (hY.toIsPreBrownianReal.covariance_eval s t).trans
      (brownianSourceJuxtaposition_preBrownian.covariance_eval s t).symm,
    brownianSourceScalarModel_modification.holder_paths,brownianSource_even_moment_modification,?_⟩
  have h : Tendsto (fun n : ℕ => (1/2:ℝ)-(1/(n:ℝ))/2) atTop (𝓝 (1/2)) := by
    simpa using (tendsto_const_nhds (x := (1/2:ℝ))).sub
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne']

/-- On the original probability space equality of continuous sample paths is
determined by the nonnegative rationals. The two printed probabilities are both one. -/
theorem brownian_continuous_versions_rational_probability {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [T2Space E] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → E) (hx : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hy : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (he : ∀ t, X t =ᵐ[P] Y t) :
    let allTimes := {ω | ∀ t : ℝ≥0, X t ω = Y t ω}
    let ratTimes := {ω | ∀ q : ℚ, 0 ≤ q → X (Real.toNNReal (q:ℝ)) ω = Y (Real.toNNReal (q:ℝ)) ω}
    allTimes =ᵐ[P] ratTimes ∧ P allTimes = P ratTimes ∧ P ratTimes = 1 := by
  let f (q : ℚ) := (q:ℝ).toNNReal
  have hsurj : Function.Surjective Real.toNNReal := fun t => ⟨(t:ℝ),by simp⟩
  have hd : DenseRange f := hsurj.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal
  have hevents : {ω | ∀ t : ℝ≥0, X t ω = Y t ω} =ᵐ[P]
      {ω | ∀ q : ℚ, 0 ≤ q → X (f q) ω = Y (f q) ω} := by
    filter_upwards [hx,hy] with ω hX hY
    change (∀ t : ℝ≥0, X t ω = Y t ω) ↔ (∀ q : ℚ, 0 ≤ q → X (f q) ω = Y (f q) ω)
    refine ⟨fun h q _ => h (f q),fun h t => ?_⟩
    have hr : (fun t => X t ω) ∘ f = (fun t => Y t ω) ∘ f := by
      funext q
      by_cases hq : 0≤q
      · exact h q hq
      · have hz : f q = f 0 := by
          simp [f,Real.toNNReal_of_nonpos (show (q:ℝ) ≤ 0 by exact_mod_cast (le_of_not_ge hq))]
        change X (f q) ω = Y (f q) ω
        rw [hz]
        exact h 0 le_rfl
    exact congrFun (hd.equalizer hX hY hr) t
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, 0≤q → X (f q) ω=Y (f q) ω :=
    (ae_all_iff.mpr (fun q : ℚ => he (f q))).mono (fun _ hw q _ => hw q)
  have hu : {ω | ∀ q : ℚ, 0≤q → X (f q) ω=Y (f q) ω} =ᵐ[P] univ := by
    filter_upwards [hrat] with ω hω
    exact ⟨fun _ => trivial,fun _ => hω⟩
  exact ⟨hevents,measure_congr hevents,(measure_congr hu).trans measure_univ⟩

/-- All countably many higher-moment versions may be realized and compared
simultaneously with the one constructed Brownian process. -/
theorem brownian_source_common_higher_versions :
    let P := preBrownianNormalProduct
    let B := brownianSourceJuxtaposition
    let Y := brownianSourceScalarModel
    ∃ Z : ℕ → ℝ≥0 → PreBrownianNormalSample → ℝ,
      (∀ k : ℕ, SourceKolmogorovModification P B (Z k) (2*((k+2:ℕ):ℝ)) (((k+2:ℕ):ℝ)-1)) ∧
      (∀ᵐ ω ∂P, (∀ k t, Z k t ω = Y t ω) ∧ ∀ T : ℝ≥0, ∀ γ : ℝ, 0<γ → γ<1/2 →
        ∃ C : ℝ≥0, ∀ s t : ℝ≥0, s ≤ T → t ≤ T → edist (Y s ω) (Y t ω) ≤ C*edist s t^γ) := by
  choose Z hZ using (fun k : ℕ => brownianSource_even_moment_modification (k+2) (by omega))
  have ha (k : ℕ) := brownianSourceScalarModel_higher_version (k+2) (by omega) (Z k) (hZ k)
  refine ⟨Z,hZ,?_⟩
  filter_upwards [ae_all_iff.mpr ha,brownianSourceScalarModel_all_subcritical_holder] with ω hω hH
  exact ⟨fun k t => (hω k t).symm,hH⟩

/-- The actual rational-time shifted LIL and critical Hölder exclusion hold
simultaneously on one event on the original Brownian probability space. -/
theorem brownian_source_lil_excludes_critical {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∀ᵐ ω ∂P, (∀ q : ℚ, let s := Real.toNNReal (q:ℝ)
      limsup (fun t : ℝ≥0 => (((B (s+t) ω-B s ω)/lliSmallTimeScale t:ℝ):EReal))
        (𝓝[>] (0:ℝ≥0)) = 1) ∧
      ∀ S : Set ℝ≥0, S.OrdConnected → (∃ a∈S, ∃ b∈S, a<b) →
        ∀ C, ¬HolderOnWith C (1/2) (fun t => B t ω) S := by
  have hq (q : ℚ) := regbm_fixed_time P B hm hi hl hc (Real.toNNReal (q:ℝ))
  filter_upwards [ae_all_iff.mpr hq,regbm_no_half_holder_any_interval P B hm hi hl hc] with ω hω hH
  exact ⟨fun q => (hω q).2,hH⟩

end ProSto.Brownian
