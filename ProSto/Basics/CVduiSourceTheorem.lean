import ProSto.Basics.CVduiLpDirect
import ProSto.Basics.CVduiLpConverse
import ProSto.Basics.UIBoundsFromTails
import ProSto.Basics.UIFromEpsDelta

/-! Source-facing Vitali theorem `cvdui`, ch-rappels.tex:894–952.
The moment proofs are identified explicitly with MemLp and eLpNorm; UI is
the source epsilon-delta criterion including the uniform moment bound. -/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProSto.Basics

theorem real_moment_eq_LpNorm_rpow
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, (‖f ω‖₊ : ℝ≥0∞) ^ p ∂μ) = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal hp.le, enorm_eq_nnnorm] using
    (lintegral_rpow_enorm_eq_rpow_eLpNorm' (μ := μ) (f := f) hp)

/-- The general source equivalence uses the actual Lᵖ seminorm and membership,
not an unconnected moment-convergence predicate. The right-hand UI is exactly
criterion(ii) of theorem `ui`, applied to the pth absolute powers. -/
theorem cvdui_source_Lp
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXn : ∀ n, Measurable (Xn n))
    (X : Ω → ℝ) (hX : Measurable X) (p : ℝ) (hp : 1 ≤ p)
    (hMem : ∀ n, MemLp (Xn n) (ENNReal.ofReal p) μ) :
    (MemLp X (ENNReal.ofReal p) μ ∧
      Tendsto (fun n => eLpNorm (Xn n - X) (ENNReal.ofReal p) μ) atTop (𝓝 0)) ↔
    ((∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε ≤ |Xn n ω - X ω|}) atTop (𝓝 0)) ∧
      HasUniformAbsoluteContinuity μ (fun n ω => ‖Xn n ω‖₊ ^ p)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hqt := ENNReal.ofReal_ne_top (r := p)
  have hfinite (f : Ω → ℝ) (hf : Measurable f) :
      MemLp f (ENNReal.ofReal p) μ ↔ ∫⁻ ω, (‖f ω‖₊ : ℝ≥0∞) ^ p ∂μ < ∞ := by
    change eLpNorm f (ENNReal.ofReal p) μ < ∞ ↔ _
    simpa only [ENNReal.toReal_ofReal hp0.le, enorm_eq_nnnorm] using
      (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq0 hqt hf.aestronglyMeasurable)
  have hErrorMeas (n : ℕ) : Measurable (Xn n - X) := (hXn n).sub hX
  constructor
  · rintro ⟨hXm, hnorm⟩
    have hmom := (ENNReal.continuous_rpow_const (y := p)).tendsto (0 : ℝ≥0∞) |>.comp hnorm
    simp only [ENNReal.zero_rpow_of_pos hp0] at hmom
    change Tendsto (fun n => eLpNorm (Xn n - X) (ENNReal.ofReal p) μ ^ p) atTop (𝓝 0) at hmom
    have hmom' : Tendsto (fun n => ∫⁻ ω, (‖Xn n ω - X ω‖₊ : ℝ≥0∞) ^ p ∂μ)
        atTop (𝓝 0) := by
      have heq : (fun n => ∫⁻ ω, (‖Xn n ω - X ω‖₊ : ℝ≥0∞) ^ p ∂μ) =
          (fun n => eLpNorm (Xn n - X) (ENNReal.ofReal p) μ ^ p) := by
        funext n
        simpa only [Pi.sub_apply] using real_moment_eq_LpNorm_rpow μ _ (hErrorMeas n) hp0
      rw [heq]
      exact hmom
    obtain ⟨hprob, hui⟩ := CVduiLpDirect.probability_and_uniformIntegrability_of_error_moment_tendsto_zero
      Xn hXn hp X hX (by
        simpa only [ENNReal.coe_rpow_of_nonneg _ hp0.le] using (hfinite X hX).mp hXm)
      (fun n => by
        simpa only [ENNReal.coe_rpow_of_nonneg _ hp0.le, Pi.sub_apply] using
          (hfinite (Xn n - X) (hErrorMeas n)).mp ((hMem n).sub hXm)) (by
        simpa only [ENNReal.coe_rpow_of_nonneg _ hp0.le] using hmom')
    refine ⟨?_, hui⟩
    intro ε hε
    have hsets (n : ℕ) : {ω | ε.toNNReal ≤ ‖Xn n ω - X ω‖₊} =
        {ω | ε ≤ |Xn n ω - X ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [← NNReal.coe_le_coe]
      change (ε.toNNReal : ℝ) ≤ ‖Xn n ω - X ω‖ ↔ _
      rw [Real.coe_toNNReal ε hε.le, Real.norm_eq_abs]
    simpa only [hsets] using hprob ε.toNNReal (Real.toNNReal_pos.mpr hε)
  · rintro ⟨hprob, hui⟩
    obtain ⟨hXm, hmom⟩ := CVduiLpConverse.finite_moment_and_error_moments_tendsto_zero
      Xn hXn hp hui X hX hprob
    refine ⟨(hfinite X hX).mpr hXm, ?_⟩
    have ht := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto (0 : ℝ≥0∞) |>.comp hmom
    simp only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)] at ht
    have heq (n : ℕ) : eLpNorm (Xn n - X) (ENNReal.ofReal p) μ =
        (∫⁻ ω, (‖Xn n ω - X ω‖₊ : ℝ≥0∞) ^ p ∂μ) ^ (1 / p) := by
      simpa only [ENNReal.toReal_ofReal hp0.le, enorm_eq_nnnorm, Pi.sub_apply] using
        eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt (hErrorMeas n).aestronglyMeasurable
    change Tendsto (fun n => (∫⁻ ω, (‖Xn n ω - X ω‖₊ : ℝ≥0∞) ^ p ∂μ) ^ (1 / p))
      atTop (𝓝 0) at ht
    have heqFun := funext heq
    rw [heqFun]
    exact ht

/-- The epsilon-delta predicate used above is exactly the tail definition
of uniform integrability. Arbitrary events are handled by measurable hulls. -/
theorem uniformAbsoluteContinuity_iff_source_tails
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ι → Ω → NNReal) (hZ : ∀ i, Measurable (Z i)) :
    HasUniformAbsoluteContinuity μ Z ↔ IsUniformlyIntegrable μ Z := by
  constructor
  · intro h
    apply UIFromEpsDelta.epsilonDelta_implies_tailCriterion hZ
    refine ⟨h.1, ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hs⟩ := h.2 ε hε
    exact ⟨δ, hδ, fun A _ hA i => hs A hA i⟩
  · intro h
    obtain ⟨hBound, hEvents⟩ := UIBoundsFromTails.tailCriterion_implies_boundedAndAbsolutelyContinuous hZ h
    refine ⟨hBound, ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hs⟩ := hEvents ε hε
    refine ⟨δ, hδ, ?_⟩
    intro A hA i
    have hHull : μ (toMeasurable μ A) ≤ δ := by rwa [measure_toMeasurable]
    have hSmall := hs (toMeasurable μ A) (measurableSet_toMeasurable μ A) hHull i
    apply le_trans ?_ hSmall
    unfold uiEventMoment UIBoundsFromTails.eventIntegral
    apply lintegral_mono
    intro ω
    by_cases hω : ω ∈ A
    · simp [hω, subset_toMeasurable μ A hω]
    · simp [hω]

/-- The source theorem with its tail-integral definition of UI, for every
finite real p≥1. The case p=1 specializes to integrability and L¹ convergence. -/
theorem cvdui_source_Lp_tails
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXn : ∀ n, Measurable (Xn n))
    (X : Ω → ℝ) (hX : Measurable X) (p : ℝ) (hp : 1 ≤ p)
    (hMem : ∀ n, MemLp (Xn n) (ENNReal.ofReal p) μ) :
    (MemLp X (ENNReal.ofReal p) μ ∧
      Tendsto (fun n => eLpNorm (Xn n - X) (ENNReal.ofReal p) μ) atTop (𝓝 0)) ↔
    ((∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε ≤ |Xn n ω - X ω|}) atTop (𝓝 0)) ∧
      IsUniformlyIntegrable μ (fun n ω => ‖Xn n ω‖₊ ^ p)) := by
  rw [cvdui_source_Lp μ Xn hXn X hX p hp hMem]
  exact and_congr Iff.rfl (uniformAbsoluteContinuity_iff_source_tails μ _ fun n =>
    (NNReal.continuous_rpow_const (zero_le_one.trans hp)).measurable.comp
      (measurable_nnnorm.comp (hXn n)))

/-- The first displayed source equivalence, stated with ordinary integrability. -/
theorem cvdui_source_L1
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXn : ∀ n, Measurable (Xn n))
    (X : Ω → ℝ) (hX : Measurable X) (hInt : ∀ n, Integrable (Xn n) μ) :
    (Integrable X μ ∧
      Tendsto (fun n => eLpNorm (Xn n - X) 1 μ) atTop (𝓝 0)) ↔
    ((∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε ≤ |Xn n ω - X ω|}) atTop (𝓝 0)) ∧
      IsUniformlyIntegrable μ (fun n ω => ‖Xn n ω‖₊)) := by
  simpa only [ENNReal.ofReal_one, NNReal.rpow_one, memLp_one_iff_integrable] using
    cvdui_source_Lp_tails μ Xn hXn X hX 1 le_rfl
      (fun n => by simpa only [ENNReal.ofReal_one] using memLp_one_iff_integrable.mpr (hInt n))

end ProSto.Basics
