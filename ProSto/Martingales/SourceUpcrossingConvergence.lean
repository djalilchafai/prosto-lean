import ProSto.Martingales.SourceUpcrossingInequality

/-!
# Convergence of L¹-bounded submartingales via Doob's upcrossing lemma

Source: `ch-martingales.tex`, proof of theorem `doobsousmartborL1` via the
upcrossing lemma, lines 2201–2221. Following the source:

1. `(b-a)E(N_n) ≤ E((X_n-a)^+) ≤ |a| + sup_k E(X_k^+)`;
2. monotone convergence gives `(b-a)E(N_∞) < ∞`;
3. `N_∞ < ∞` a.s. on a measurable event `Ω_{a,b}`, and on the countable
   intersection over rationals `a<b`;
4. lemma `mondes` gives a.s. convergence in `[-∞,+∞]`;
5. Fatou's lemma makes the a.s. limit integrable, hence finite a.s.

No previously proved convergence theorem is used.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProSto.Martingales

open Classical

theorem source_posPart_shift_le (x a : ℝ) : (x - a)⁺ ≤ |a| + x⁺ := by
  rw [posPart_def, posPart_def, sup_le_iff]
  constructor
  · have h1 : x ≤ x ⊔ 0 := le_sup_left
    have h2 : -a ≤ |a| := neg_le_abs a
    linarith
  · have h1 : (0 : ℝ) ≤ x ⊔ 0 := le_sup_right
    have h2 : 0 ≤ |a| := abs_nonneg a
    linarith

/-- Source lines 2202–2210: for every `a<b` and `n`,
`(b-a)E(N_n([a,b],X)) ≤ E((X_n-a)^+) ≤ |a| + sup_k E(X_k^+)`. -/
theorem source_upcrossing_mean_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (hPos : BddAbove (Set.range fun k => ∫ ω, (X k ω)⁺ ∂μ))
    {a b : ℝ} (hab : a < b) (n : ℕ) :
    (b - a) * (∫ ω, (sourceUpcrossingsAt (fun i => X i ω) a b n : ℝ) ∂μ) ≤
      ∫ ω, (X n ω - a)⁺ ∂μ ∧
    (∫ ω, (X n ω - a)⁺ ∂μ) ≤ |a| + ⨆ k, ∫ ω, (X k ω)⁺ ∂μ := by
  have hInt : ∀ k, Integrable (fun ω => (X k ω - a)⁺) μ := fun k =>
    ((hX.integrable k).sub (integrable_const a)).pos_part
  have hIntP : ∀ k, Integrable (fun ω => (X k ω)⁺) μ := fun k =>
    (hX.integrable k).pos_part
  constructor
  · have h := source_doob_upcrossing_inequality μ ℱ X hX a b hab n
    rw [integral_sub (hInt n) (hInt 0)] at h
    have h0 : 0 ≤ ∫ ω, (X 0 ω - a)⁺ ∂μ := integral_nonneg fun ω => posPart_nonneg _
    linarith
  · calc (∫ ω, (X n ω - a)⁺ ∂μ) ≤ ∫ ω, (|a| + (X n ω)⁺) ∂μ :=
          integral_mono (hInt n) ((integrable_const _).add (hIntP n))
            (fun ω => source_posPart_shift_le (X n ω) a)
      _ = |a| + ∫ ω, (X n ω)⁺ ∂μ := by
          rw [integral_add (integrable_const _) (hIntP n)]
          simp
      _ ≤ |a| + ⨆ k, ∫ ω, (X k ω)⁺ ∂μ := by
          gcongr
          exact le_ciSup hPos n

theorem source_upcrossingsAt_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    {a b : ℝ} (hab : a < b) (n : ℕ) :
    Measurable (fun ω => (sourceUpcrossingsAt (fun i => X i ω) a b n : ℝ≥0∞)) := by
  have h := ((source_upcrossing_adaptation ℱ X hX hab).2.2 n).mono (ℱ.le n) le_rfl
  exact measurable_from_top.comp h

theorem source_upcrossingCount_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    {a b : ℝ} (hab : a < b) :
    Measurable (fun ω => sourceUpcrossingCount (fun i => X i ω) a b) := by
  have heq : (fun ω => sourceUpcrossingCount (fun i => X i ω) a b) =
      fun ω => ⨆ n, (sourceUpcrossingsAt (fun i => X i ω) a b n : ℝ≥0∞) := by
    funext ω
    exact (source_upcrossing_count_iSup (fun i => X i ω) a b hab).symm
  rw [heq]
  exact Measurable.iSup fun n => source_upcrossingsAt_measurable ℱ X hX hab n

/-- Source lines 2211–2215: by monotone convergence,
`(b-a)E(N_∞([a,b],X)) < ∞`. -/
theorem source_upcrossing_total_mean_finite
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (hPos : BddAbove (Set.range fun k => ∫ ω, (X k ω)⁺ ∂μ))
    {a b : ℝ} (hab : a < b) :
    (∫⁻ ω, sourceUpcrossingCount (fun i => X i ω) a b ∂μ) =
        ⨆ n, ∫⁻ ω, (sourceUpcrossingsAt (fun i => X i ω) a b n : ℝ≥0∞) ∂μ ∧
    ENNReal.ofReal (b - a) * (∫⁻ ω, sourceUpcrossingCount (fun i => X i ω) a b ∂μ) < ⊤ ∧
    (∫⁻ ω, sourceUpcrossingCount (fun i => X i ω) a b ∂μ) < ⊤ := by
  set C := |a| + ⨆ k, ∫ ω, (X k ω)⁺ ∂μ
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmono := source_upcrossing_means_monotone_limit μ ℱ X hX.stronglyAdapted a b hab
  have hsup : (⨆ n, ∫⁻ ω, (sourceUpcrossingsAt (fun i => X i ω) a b n : ℝ≥0∞) ∂μ) =
      ∫⁻ ω, sourceUpcrossingCount (fun i => X i ω) a b ∂μ := hmono.2.1
  have hbound : ∀ n, (∫⁻ ω, (sourceUpcrossingsAt (fun i => X i ω) a b n : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal (C / (b - a)) := by
    intro n
    have hCountInt := sourceUpcrossingsAt_integrable μ ℱ X hX.stronglyAdapted hab n
    have hEq : (∫⁻ ω, (sourceUpcrossingsAt (fun i => X i ω) a b n : ℝ≥0∞) ∂μ) =
        ENNReal.ofReal (∫ ω, (sourceUpcrossingsAt (fun i => X i ω) a b n : ℝ) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hCountInt
        (Eventually.of_forall fun ω => Nat.cast_nonneg _)]
      simp
    rw [hEq]
    apply ENNReal.ofReal_le_ofReal
    have h := source_upcrossing_mean_bound μ ℱ X hX hPos hab n
    rw [le_div_iff₀ hba]
    linarith [h.1, h.2]
  have hI : (∫⁻ ω, sourceUpcrossingCount (fun i => X i ω) a b ∂μ) ≤
      ENNReal.ofReal (C / (b - a)) := by
    rw [← hsup]; exact iSup_le hbound
  have hIfin : (∫⁻ ω, sourceUpcrossingCount (fun i => X i ω) a b ∂μ) < ⊤ :=
    lt_of_le_of_lt hI ENNReal.ofReal_lt_top
  exact ⟨hsup.symm, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIfin, hIfin⟩

/-- A real sequence converging in `[-∞,+∞]` whose `liminf ‖x_n‖` is finite
converges in `ℝ`, and the norm of its limit is that `liminf`. -/
theorem source_ereal_limit_finite_of_liminf_enorm (x : ℕ → ℝ) {l : EReal}
    (hl : Tendsto (fun n => (x n : EReal)) atTop (𝓝 l))
    (hg : liminf (fun n => ‖x n‖ₑ) atTop < ⊤) :
    ∃ r : ℝ, Tendsto x atTop (𝓝 r) ∧ ‖r‖ₑ = liminf (fun n => ‖x n‖ₑ) atTop := by
  set g := liminf (fun n => ‖x n‖ₑ) atTop with hgdef
  have hcontra : (∀ M : ℝ, 0 ≤ M → ∀ᶠ n in atTop, ENNReal.ofReal M ≤ ‖x n‖ₑ) → False := by
    intro hM
    set c := g.toReal
    have hc : 0 ≤ c + 1 := by positivity
    have h1 : ENNReal.ofReal (c + 1) ≤ g := le_liminf_of_le (by isBoundedDefault) (hM _ hc)
    rw [← ENNReal.ofReal_toReal hg.ne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h1
    linarith
  induction l using EReal.rec with
  | bot =>
      exfalso
      apply hcontra
      intro M hM
      filter_upwards [(EReal.tendsto_nhds_bot_iff_real.mp hl) (-M)] with n hn
      have hn' : x n < -M := by exact_mod_cast hn
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by rw [abs_of_neg (by linarith)]; linarith)
  | top =>
      exfalso
      apply hcontra
      intro M hM
      filter_upwards [(EReal.tendsto_nhds_top_iff_real.mp hl) M] with n hn
      have hn' : M < x n := by exact_mod_cast hn
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by rw [abs_of_pos (by linarith)]; linarith)
  | coe r =>
      have hr : Tendsto x atTop (𝓝 r) := EReal.tendsto_coe.mp hl
      refine ⟨r, hr, ?_⟩
      exact ((continuous_eNorm.tendsto r).comp hr).liminf_eq.symm

/-- Source lines 2216–2221: `N_∞([a,b],X) < ∞` a.s. on a measurable event
`Ω_{a,b}`; a.s. simultaneously for all rationals `a<b`; hence (lemma `mondes`)
a.s. convergence in `[-∞,+∞]`; and by Fatou's lemma the a.s. limit is
integrable, hence finite a.s.: `X_n → X_∞ ∈ L¹` a.s. -/
theorem source_submartingale_L1_bounded_convergence_via_upcrossings
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (hBound : BddAbove (Set.range fun n => ∫ ω, |X n ω| ∂μ)) :
    (∀ a b : ℚ, a < b →
      MeasurableSet {ω | sourceUpcrossingCount (fun i => X i ω) (a : ℝ) (b : ℝ) < ⊤} ∧
      ∀ᵐ ω ∂μ, sourceUpcrossingCount (fun i => X i ω) (a : ℝ) (b : ℝ) < ⊤) ∧
    (∀ᵐ ω ∂μ, ∀ a b : ℚ, a < b →
      sourceUpcrossingCount (fun i => X i ω) (a : ℝ) (b : ℝ) < ⊤) ∧
    (∀ᵐ ω ∂μ, ∃ l : EReal, Tendsto (fun n => (X n ω : EReal)) atTop (𝓝 l)) ∧
    (∫⁻ ω, liminf (fun n => ‖X n ω‖ₑ) atTop ∂μ) < ⊤ ∧
    ∃ L : Ω → ℝ, Integrable L μ ∧ ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (L ω)) := by
  have hAd := hX.stronglyAdapted
  have hPos : BddAbove (Set.range fun k => ∫ ω, (X k ω)⁺ ∂μ) := by
    obtain ⟨C, hC⟩ := hBound
    refine ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    refine le_trans (integral_mono (hX.integrable k).pos_part (hX.integrable k).abs
      (fun ω => ?_)) (hC ⟨k, rfl⟩)
    rw [posPart_def]
    exact sup_le (le_abs_self _) (abs_nonneg _)
  have hfin : ∀ a b : ℚ, a < b →
      MeasurableSet {ω | sourceUpcrossingCount (fun i => X i ω) (a : ℝ) (b : ℝ) < ⊤} ∧
      ∀ᵐ ω ∂μ, sourceUpcrossingCount (fun i => X i ω) (a : ℝ) (b : ℝ) < ⊤ := by
    intro a b hab
    have habR : (a : ℝ) < b := by exact_mod_cast hab
    have hmeas := source_upcrossingCount_measurable ℱ X hAd habR
    refine ⟨measurableSet_lt hmeas measurable_const, ?_⟩
    exact ae_lt_top hmeas (source_upcrossing_total_mean_finite μ ℱ X hX hPos habR).2.2.ne
  have hall : ∀ᵐ ω ∂μ, ∀ a b : ℚ, a < b →
      sourceUpcrossingCount (fun i => X i ω) (a : ℝ) (b : ℝ) < ⊤ := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases hab : a < b
    · filter_upwards [(hfin a b hab).2] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hab
  have hconv : ∀ᵐ ω ∂μ, ∃ l : EReal, Tendsto (fun n => (X n ω : EReal)) atTop (𝓝 l) := by
    filter_upwards [hall] with ω hω using (source_mondes (fun i => X i ω)).2 hω
  -- Fatou
  have hXmeas : ∀ n, Measurable (X n) := fun n => ((hAd n).mono (ℱ.le n)).measurable
  set g : Ω → ℝ≥0∞ := fun ω => liminf (fun n => ‖X n ω‖ₑ) atTop with hgdef
  have hgmeas : Measurable g := Measurable.liminf fun n => (hXmeas n).eNorm
  obtain ⟨C, hC⟩ := hBound
  have hFatou : (∫⁻ ω, g ω ∂μ) ≤ ENNReal.ofReal C := by
    refine (lintegral_liminf_le' fun n => (hXmeas n).eNorm.aemeasurable).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hX.integrable n)]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hC ⟨n, rfl⟩)
  have hgfin : (∫⁻ ω, g ω ∂μ) < ⊤ := lt_of_le_of_lt hFatou ENNReal.ofReal_lt_top
  have hglt : ∀ᵐ ω ∂μ, g ω < ⊤ := ae_lt_top hgmeas hgfin.ne
  have hreal : ∀ᵐ ω ∂μ, ∃ r : ℝ, Tendsto (fun n => X n ω) atTop (𝓝 r) ∧ ‖r‖ₑ = g ω := by
    filter_upwards [hconv, hglt] with ω hω hgω
    obtain ⟨l, hl⟩ := hω
    exact source_ereal_limit_finite_of_liminf_enorm (fun n => X n ω) hl hgω
  let L : Ω → ℝ := fun ω =>
    if h : ∃ r : ℝ, Tendsto (fun n => X n ω) atTop (𝓝 r) ∧ ‖r‖ₑ = g ω then h.choose else 0
  have hL : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (L ω)) ∧ ‖L ω‖ₑ = g ω := by
    filter_upwards [hreal] with ω hω
    simp only [L, dite_eq_left hω]
    exact hω.choose_spec
  have hLmeas : AEStronglyMeasurable L μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hXmeas n).aestronglyMeasurable)
      (hL.mono fun ω h => h.1)
  refine ⟨hfin, hall, hconv, hgfin, L, ⟨hLmeas, ?_⟩, hL.mono fun ω h => h.1⟩
  unfold HasFiniteIntegral
  calc (∫⁻ ω, ‖L ω‖ₑ ∂μ) = ∫⁻ ω, g ω ∂μ := lintegral_congr_ae (hL.mono fun ω h => h.2)
    _ < ⊤ := hgfin

end ProSto.Martingales
