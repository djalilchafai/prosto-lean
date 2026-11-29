import ProSto.Martingales.ReverseMartingaleSourceTheorem

/-! ch-martingales.tex lines 2552–2592: Theorem `cvmarenv` (convergence of
reversed martingales), the negative-time reformulation (lines 2557–2561), and
the steps of its proof. Thin bindings to the accepted modules
`ReverseMartingaleSource*`. -/
open MeasureTheory Filter
open scoped Topology ENNReal
namespace ProSto.Martingales
noncomputable section

/-- Theorem `cvmarenv` (lines 2552–2553): a reversed martingale converges a.s.
and in `L¹` to some `X_∞ ∈ L¹`. -/
theorem source_reversed_martingale_convergence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : SourceReverseMartingale G X μ) :
    ∃ L : Ω → ℝ, Integrable L μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (X n - L) 1 μ) atTop (𝓝 0) :=
  cvmarenv_source G hX.decreasing hX.le_ambient X hX.measurable hX.integrable hX.step

/-- A sequence indexed by `ℤ` tends to `l` as `n → -∞` as soon as its values at
`n = -k`, `k ∈ ℕ`, tend to `l` as `k → ∞` (values at `n > 0` are irrelevant). -/
theorem tendsto_atBot_of_tendsto_neg_nat {β : Type*} {f : ℤ → β} {l : Filter β}
    (h : Tendsto (fun k : ℕ => f (-(k:ℤ))) atTop l) : Tendsto f atBot l := by
  have hT : Tendsto (fun n : ℤ => (-n).toNat) atBot atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_le_atBot (-(b:ℤ))] with n hn
    omega
  apply (h.comp hT).congr'
  filter_upwards [eventually_le_atBot (0:ℤ)] with n hn
  simp only [Function.comp_apply]
  congr 1
  omega

/-- Lines 2557–2561, negative time: if `(F_n)_{n≤0}` is increasing,
`X_n ∈ L¹(F_n)` and `E(X_{n+1} | F_n) = X_n` for `n < 0`, then `X_n → X_{-∞} ∈ L¹`
a.s. and in `L¹` as `n → -∞`. Only indices `n ≤ 0` enter the hypotheses. -/
theorem source_reversed_martingale_negative_time
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : ℤ → MeasurableSpace Ω) (hG : ∀ m n, m ≤ n → n ≤ 0 → G m ≤ G n)
    (hGle : ∀ n ≤ 0, G n ≤ mΩ) (X : ℤ → Ω → ℝ)
    (hMeas : ∀ n ≤ 0, StronglyMeasurable[G n] (X n))
    (hInt : ∀ n ≤ 0, Integrable (X n) μ)
    (hStep : ∀ n < 0, μ[X (n+1) | G n] =ᵐ[μ] X n) :
    ∃ L : Ω → ℝ, Integrable L μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atBot (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (X n - L) 1 μ) atBot (𝓝 0) := by
  have hR : SourceReverseMartingale (fun k : ℕ => G (-(k:ℤ))) (fun k : ℕ => X (-(k:ℤ))) μ := by
    refine ⟨fun i j hij => hG _ _ (by omega) (by omega), fun k => hGle _ (by omega),
      fun k => hMeas _ (by omega), fun k => hInt _ (by omega), fun k => ?_⟩
    have h := hStep (-((k+1 : ℕ):ℤ)) (by omega)
    have he : -((k+1 : ℕ):ℤ) + 1 = -(k:ℤ) := by push_cast; ring
    rw [he] at h
    exact h
  obtain ⟨L, hL, hAE, hL1⟩ := source_reversed_martingale_convergence hR
  refine ⟨L, hL, ?_, tendsto_atBot_of_tendsto_neg_nat hL1⟩
  filter_upwards [hAE] with ω hω
  exact tendsto_atBot_of_tendsto_neg_nat hω

/-- Lines 2564–2569: for fixed `K`, `Y^K_n = X_{K-n}` is a martingale for
`F^K_n = F_{K-n}` on the horizon `K` (so `-Y^K` too), and an upcrossing of
`-Y^K` through `[-b,-a]` corresponds exactly to an upcrossing of `X_0,…,X_K`
through `[a,b]`. -/
theorem source_reversed_finite_horizon
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : SourceReverseMartingale G X μ) (K : ℕ) :
    (∀ n, sourceReverseHorizonFiltration hX K n = G (K-n)) ∧
    Martingale (fun n => X (K-n)) (sourceReverseHorizonFiltration hX K) μ ∧
    Martingale (fun n ω => -X (K-n) ω) (sourceReverseHorizonFiltration hX K) μ ∧
    ∀ (a b : ℝ), a < b → ∀ ω,
      sourceUpcrossingsAt (fun k => -X (K-k) ω) (-b) (-a) K =
        sourceUpcrossingsAt (fun k => X k ω) a b K :=
  ⟨fun _ => rfl, hX.finite_horizon K, (hX.finite_horizon K).neg,
    fun _ _ hab ω => sourceUpcrossingsAt_reverse (fun k => X k ω) hab K⟩

/-- Lines 2570–2573: `(b-a) E(N_K([a,b],X)) ≤ E((b-X_0)^+)`. -/
theorem source_reversed_upcrossing_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : SourceReverseMartingale G X μ)
    (a b : ℝ) (hab : a < b) (K : ℕ) :
    (b-a) * (∫ ω, (sourceUpcrossingsAt (fun k => X k ω) a b K : ℝ) ∂μ) ≤
      ∫ ω, (b - X 0 ω)⁺ ∂μ :=
  hX.upcrossing_bound a b hab K

/-- Lines 2574–2578: letting `K → ∞` with monotone convergence,
`(b-a) E(N_∞([a,b],X)) ≤ E((b-X_0)^+) < ∞`, where
`N_∞ = sup_K N_K` (extended-valued). -/
theorem source_reversed_upcrossing_bound_infinite
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : SourceReverseMartingale G X μ)
    (a b : ℝ) (hab : a < b) :
    ENNReal.ofReal (b-a) *
        (∫⁻ ω, ⨆ K, (sourceUpcrossingsAt (fun k => X k ω) a b K : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal (∫ ω, (b - X 0 ω)⁺ ∂μ) ∧
    ENNReal.ofReal (∫ ω, (b - X 0 ω)⁺ ∂μ) < ∞ := by
  refine ⟨?_, ENNReal.ofReal_lt_top⟩
  let A : Filtration ℕ mΩ :=
    { seq := fun _ => mΩ, mono' := fun _ _ _ => le_rfl, le' := fun _ => le_rfl }
  have hadapt : StronglyAdapted A X := fun n => (hX.measurable n).mono (hX.le_ambient n)
  have hcount (K : ℕ) (ω : Ω) : (sourceUpcrossingsAt (fun k => X k ω) a b K : ℝ≥0∞) =
      (upcrossingsBefore a b X (K+1) ω : ℝ≥0∞) := by
    rw [sourceUpcrossingsAt_eq_bounded_count X hab]
  simp_rw [hcount]
  have hmeas (N : ℕ) : Measurable (fun ω => (upcrossingsBefore a b X (N+1) ω : ℝ≥0∞)) :=
    measurable_from_top.comp (hadapt.measurable_upcrossingsBefore hab)
  have hmon : ∀ᵐ ω ∂μ, Monotone (fun N => (upcrossingsBefore a b X (N+1) ω : ℝ≥0∞)) := by
    filter_upwards with ω i j hij
    exact Nat.cast_le.mpr (upcrossingsBefore_mono (f := X) hab (by omega) ω)
  rw [lintegral_iSup' (fun n => (hmeas n).aemeasurable) hmon, ENNReal.mul_iSup]
  apply iSup_le
  intro K
  have hb := hX.upcrossing_bound a b hab K
  simp_rw [sourceUpcrossingsAt_eq_bounded_count X hab] at hb
  have hInt : Integrable (fun ω => (upcrossingsBefore a b X (K+1) ω : ℝ)) μ :=
    hadapt.integrable_upcrossingsBefore hab
  have he : (∫⁻ ω, (upcrossingsBefore a b X (K+1) ω : ℝ≥0∞) ∂μ) =
      ENNReal.ofReal (∫ ω, (upcrossingsBefore a b X (K+1) ω : ℝ) ∂μ) := by
    convert (ofReal_integral_eq_lintegral_ofReal hInt
      (ae_of_all μ fun ω => Nat.cast_nonneg (upcrossingsBefore a b X (K+1) ω))).symm using 1
    simp
  rw [he, ← ENNReal.ofReal_mul (by linarith : 0 ≤ b-a)]
  exact ENNReal.ofReal_le_ofReal hb

/-- Lines 2579–2582: for all rationals `a<b` the number of upcrossings is finite
a.s.; by the upcrossing characterisation of convergence (lemma `mondes`),
`X_n` converges a.s. in `ℝ̄`. -/
theorem source_reversed_finite_upcrossings_extended_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : SourceReverseMartingale G X μ) :
    (∀ a b : ℚ, a < b →
      ∀ᵐ ω ∂μ, sourceUpcrossingCount (fun n => X n ω) (a:ℝ) (b:ℝ) < ⊤) ∧
    ∀ᵐ ω ∂μ, ∃ L : EReal, Tendsto (fun n => (X n ω : EReal)) atTop (𝓝 L) :=
  ⟨fun _ _ hab => hX.finite_rational_upcrossings (by exact_mod_cast hab), hX.extended_limit⟩

/-- Lines 2583–2587: `E|X_{n+1}| ≤ E|X_n| ≤ E|X_0|`. -/
theorem source_reversed_L1_norm_decreasing
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : SourceReverseMartingale G X μ) (n : ℕ) :
    (∫ ω, |X (n+1) ω| ∂μ) ≤ ∫ ω, |X n ω| ∂μ ∧ (∫ ω, |X n ω| ∂μ) ≤ ∫ ω, |X 0 ω| ∂μ :=
  ⟨hX.norm_integral_antitone (Nat.le_succ n), hX.norm_integral_le_initial n⟩

/-- Lines 2588–2592: Fatou makes the limit finite a.s. and in `L¹`; by iteration
`X_n = E(X_0 | F_n)`; hence `(X_n)` is uniformly integrable and the a.s.
convergence also holds in `L¹`. -/
theorem source_reversed_fatou_ui_L1
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : SourceReverseMartingale G X μ) :
    (∃ L : Ω → ℝ, Integrable L μ ∧ (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))) ∧
      (∫ ω, ‖L ω‖ ∂μ) ≤ ∫ ω, ‖X 0 ω‖ ∂μ) ∧
    (∀ n, μ[X 0 | G n] =ᵐ[μ] X n) ∧ UniformIntegrable X 1 μ ∧
    ∀ L : Ω → ℝ, Integrable L μ → (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))) →
      Tendsto (fun n => eLpNorm (X n - L) 1 μ) atTop (𝓝 0) := by
  refine ⟨hX.real_integrable_limit, hX.closed, hX.uniformIntegrable, fun L hL hAE => ?_⟩
  exact (tendsto_L1_iff_uniformIntegrable_of_ae_tendsto X L
    (fun n => memLp_one_iff_integrable.mpr (hX.integrable n))
    (memLp_one_iff_integrable.mpr hL) hAE).mpr hX.uniformIntegrable

end
end ProSto.Martingales
