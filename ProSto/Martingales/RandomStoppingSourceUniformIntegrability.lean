import ProSto.Martingales.DoobStoppingFullSourceTheorem

/-!
# Every original stopping alternative yields a UI stopped family

Source: `ch-martingales.tex:1289–1340`. This supplies the reduction of the
bounded and integrable-time cases to the source UI truncation argument.
Every majorant is constructed, and the original WithTop stopping time is kept.
-/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Martingales

theorem source_uniformIntegrable_of_integrable_dominator
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : ι → Ω → ℝ) (hm : ∀ i, AEStronglyMeasurable (Y i) μ)
    (D : Ω → ℝ) (hD : Integrable D μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ D ω) : UniformIntegrable Y 1 μ := by
  have hc : UniformIntegrable (fun _ : ι => D) 1 μ :=
    uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hD)
  have he (i : ι) : (‖Y i ·‖ₑ) ≤ᵐ[μ] (‖D ·‖ₑ) := by
    filter_upwards [hb i] with ω hω
    have hh : ‖Y i ω‖ ≤ ‖D ω‖ := hω.trans (le_abs_self (D ω))
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hh
  refine ⟨hc.1.ae_mono hm he, ?_⟩
  obtain ⟨C, hC⟩ := hc.2
  exact ⟨C, fun i => (eLpNorm_mono_enorm_ae (hm i) (he i)).trans (hC i)⟩

/-- The bounded-time finite-coordinate majorant is actually constructed. -/
theorem source_bounded_stopping_integrable_dominator
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (hi : ∀ n, Integrable (X n) μ)
    (T : Ω → WithTop ℕ) (N : ℕ) (hb : ∀ᵐ ω ∂μ, T ω ≤ (N : WithTop ℕ)) :
    ∃ D : Ω → ℝ, Integrable D μ ∧
      ∀ n, ∀ᵐ ω ∂μ, ‖stoppedProcess X T n ω‖ ≤ D ω := by
  let D : Ω → ℝ := fun ω => ∑ k ∈ Finset.range (N + 1), ‖X k ω‖
  have hD : Integrable D μ := by
    convert integrable_finsetSum' (Finset.range (N + 1)) (fun k _ => (hi k).norm) using 1
    funext ω
    simp [D]
  refine ⟨D, hD, ?_⟩
  intro n
  filter_upwards [hb] with ω hω
  cases ht : T ω with
  | top => simp only [ht, top_le_iff, Nat.cast_withTop, WithTop.coe_ne_top] at hω
  | coe t =>
    have htN : t ≤ N := by
      have h := hω
      rw [ht] at h
      simpa only [Nat.cast_withTop, WithTop.coe_le_coe] using h
    rw [sourceStoppedProcess_of_finite_value X T n ω t (by simpa only [Nat.cast_withTop] using ht)]
    change ‖X (min n t) ω‖ ≤ ∑ k ∈ Finset.range (N + 1), ‖X k ω‖
    exact Finset.single_le_sum (fun k _ => norm_nonneg (X k ω))
      (Finset.mem_range.mpr (by omega))

/-- The original three stopping hypotheses all supply AE finiteness and UI. -/
theorem source_stopping_alternatives_ae_finite_uniformIntegrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hi : ∀ n, Integrable (X n) μ) (hm : ∀ n, Measurable (X n))
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (ha : SourceDoobStoppingAlternative μ ℱ X T) :
    (∀ᵐ ω ∂μ, T ω ≠ ⊤) ∧ UniformIntegrable (stoppedProcess X T) 1 μ := by
  have hym (n : ℕ) : AEStronglyMeasurable (stoppedProcess X T n) μ :=
    (integrable_stoppedProcess hT hi n).aestronglyMeasurable
  rcases ha with ⟨N, hb⟩ | ⟨hf, hui⟩ | ⟨C, hmean, hosc⟩
  · refine ⟨?_, ?_⟩
    · filter_upwards [hb] with ω hω
      exact ne_top_of_le_ne_top (by simp) hω
    · obtain ⟨D, hD, hd⟩ := source_bounded_stopping_integrable_dominator μ X hi T N hb
      exact source_uniformIntegrable_of_integrable_dominator μ _ hym D hD hd
  · exact ⟨hf, hui⟩
  · have hosc' : ∀ n, μ[(fun ω => |X (n + 1) ω - X n ω|) | ℱ n] ≤ᵐ[μ]
        fun _ => max C 0 := by
      intro n
      filter_upwards [hosc n] with ω hω
      exact hω.trans (le_max_left C 0)
    obtain ⟨hD, hb⟩ := sourceStoppingVariation_integrable_dominator μ ℱ X hi hm T hT
      (max C 0) (le_max_right _ _) hosc' hmean
    exact ⟨source_stoppingTime_ae_finite_of_finite_mean μ ℱ T hT hmean,
      source_uniformIntegrable_of_integrable_dominator μ _ hym _ hD hb⟩

end ProSto.Martingales
