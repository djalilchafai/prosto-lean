import ProSto.Martingales.ReverseMartingaleSourceFiniteHorizon
import ProSto.Martingales.ReverseMartingaleSourceCrossingReversal
import ProSto.Martingales.UpcrossingMondesCriterion

/-! Source `cvmarenv`: apply the already established source Doob inequality
to the negative finite-horizon reversal. Monotone convergence bounds the
infinite number of crossings, hence the source mondes criterion applies. -/
open MeasureTheory Filter
open scoped Topology ENNReal
namespace ProSto.Martingales

theorem SourceReverseMartingale.upcrossing_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : SourceReverseMartingale G X μ) (a b : ℝ) (hab : a<b) (K : ℕ) :
    (b-a) * (∫ ω, (sourceUpcrossingsAt (fun k => X k ω) a b K : ℝ) ∂μ) ≤
      ∫ ω, (b-X 0 ω)⁺ ∂μ := by
  have h := doobUpcrossing_full_source_inequality μ (sourceReverseHorizonFiltration hX K)
    (fun n ω => -X (K-n) ω) (hX.finite_horizon K).neg.submartingale (-b) (-a) (by linarith) K
  have hc (ω : Ω) := sourceUpcrossingsAt_reverse (fun k => X k ω) hab K
  simp only [hc, neg_sub_neg, Nat.sub_self, Nat.sub_zero] at h
  have hi0 : Integrable (fun ω => (b-X 0 ω)⁺) μ :=
    ((integrable_const b).sub (hX.integrable 0)).pos_part
  have hiK : Integrable (fun ω => (b-X K ω)⁺) μ :=
    ((integrable_const b).sub (hX.integrable K)).pos_part
  exact h.trans (integral_mono_ae (hi0.sub hiK) hi0
    (ae_of_all μ fun ω => sub_le_self _ (posPart_nonneg _)))

theorem sourceUpcrossingCount_finite_of_bounded_counts (x : ℕ → ℝ)
    {a b : ℝ} (hab : a<b) (B : ℕ)
    (hB : ∀ K, sourceUpcrossingsAt x a b K ≤ B) : sourceUpcrossingCount x a b < ⊤ := by
  rw [sourceUpcrossingCount_lt_top_iff_finite]
  apply (Set.finite_Iic B).subset
  intro k hk
  obtain ⟨t,ht⟩ := hk
  have hc : SourceBoundedCrossingChain x a b (k+1) 0 t :=
    (sourceBoundedChain_iff_completion x hab (k+1) 0 t (Nat.zero_le t)).mpr
      ⟨t,by simpa only [upcrossingStateFrom_zero_eq_source] using ht,le_rfl⟩
  have hn := (sourceUpcrossingsAt_le_iff_bounded_chain x hab t (k+1)).mpr hc
  exact (Nat.le_succ k).trans (hn.trans (hB t))

theorem SourceReverseMartingale.finite_rational_upcrossings
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : SourceReverseMartingale G X μ) {a b : ℝ} (hab : a<b) :
    ∀ᵐ ω ∂μ, sourceUpcrossingCount (fun n => X n ω) a b < ⊤ := by
  let A : Filtration ℕ mΩ := { seq := fun _ => mΩ, mono' := fun _ _ _ => le_rfl, le' := fun _ => le_rfl }
  have hadapt : StronglyAdapted A X := fun n => (hX.measurable n).mono (hX.le_ambient n)
  have hmeas (N : ℕ) : Measurable (fun ω => (upcrossingsBefore a b X N ω : ℝ≥0∞)) :=
    measurable_from_top.comp (hadapt.measurable_upcrossingsBefore hab)
  have hmon : ∀ᵐ ω ∂μ, Monotone (fun N => (upcrossingsBefore a b X N ω : ℝ≥0∞)) := by
    filter_upwards with ω i j hij
    change (upcrossingsBefore a b X i ω : ℝ≥0∞) ≤ (upcrossingsBefore a b X j ω : ℝ≥0∞)
    exact Nat.cast_le.mpr (upcrossingsBefore_mono (f := X) hab hij ω)
  have hMCT := lintegral_iSup' (μ := μ) (fun n => (hmeas n).aemeasurable) hmon
  have hInt (N : ℕ) : Integrable (fun ω => (upcrossingsBefore a b X N ω : ℝ)) μ :=
    hadapt.integrable_upcrossingsBefore hab
  have hfiniteBound : ENNReal.ofReal (b-a) *
      (∫⁻ ω, upcrossings a b X ω ∂μ) ≤ ENNReal.ofReal (∫ ω, (b-X 0 ω)⁺ ∂μ) := by
    unfold upcrossings
    rw [hMCT, ENNReal.mul_iSup]
    apply iSup_le
    intro N
    cases N with
    | zero => simp
    | succ K =>
      have hb := hX.upcrossing_bound a b hab K
      simp_rw [sourceUpcrossingsAt_eq_bounded_count X hab] at hb
      have he : (∫⁻ ω, (upcrossingsBefore a b X (K+1) ω : ℝ≥0∞) ∂μ) =
          ENNReal.ofReal (∫ ω, (upcrossingsBefore a b X (K+1) ω : ℝ) ∂μ) := by
        convert (ofReal_integral_eq_lintegral_ofReal (hInt (K+1))
          (ae_of_all μ fun ω => Nat.cast_nonneg (upcrossingsBefore a b X (K+1) ω))).symm using 1
        simp
      rw [he, ← ENNReal.ofReal_mul (by linarith : 0≤b-a)]
      exact ENNReal.ofReal_le_ofReal hb
  have hlinfinite : (∫⁻ ω, upcrossings a b X ω ∂μ) < ⊤ := by
    have hp : ENNReal.ofReal (b-a) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    have hm : ENNReal.ofReal (b-a) * (∫⁻ ω, upcrossings a b X ω ∂μ) < ⊤ :=
      hfiniteBound.trans_lt ENNReal.ofReal_lt_top
    by_contra hnot
    have ht : (∫⁻ ω, upcrossings a b X ω ∂μ) = ⊤ := top_le_iff.mp (not_lt.mp hnot)
    rw [ht] at hm
    simp [hp] at hm
  have hae : ∀ᵐ ω ∂μ, upcrossings a b X ω < ⊤ := ae_lt_top (Measurable.iSup hmeas) hlinfinite.ne
  filter_upwards [hae] with ω hω
  obtain ⟨B,hB⟩ := upcrossings_lt_top_iff.mp hω
  exact sourceUpcrossingCount_finite_of_bounded_counts (fun n => X n ω) hab B
    (fun K => by simpa only [sourceUpcrossingsAt_eq_bounded_count X hab] using hB (K+1))

theorem SourceReverseMartingale.extended_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : SourceReverseMartingale G X μ) :
    ∀ᵐ ω ∂μ, ∃ L : EReal, Tendsto (fun n => (X n ω : EReal)) atTop (𝓝 L) := by
  have hall : ∀ᵐ ω ∂μ, ∀ a b : ℚ, a<b →
      sourceUpcrossingCount (fun n => X n ω) (a:ℝ) (b:ℝ) < ⊤ := by
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro b
    by_cases hab : a<b
    · exact (hX.finite_rational_upcrossings (by exact_mod_cast hab)).mono fun ω h _ => h
    · exact ae_of_all μ fun _ h => (hab h).elim
  filter_upwards [hall] with ω hω
  exact (mondes_upcrossing_criterion (fun n => X n ω)).mpr hω

end ProSto.Martingales
