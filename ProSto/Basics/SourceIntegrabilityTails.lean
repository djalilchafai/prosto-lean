import ProSto.Basics.UniformIntegrabilityValleePoussin
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! ch-rappels.tex lines 660–667: integrability characterized by vanishing
absolute tails `E(|X| 1_{|X| ≥ R}) → 0`, and the defining property (i) of a
uniformly integrable family. Expectations of the nonnegative variables
`|X| 1_{|X| ≥ R}` are taken as extended (lower) integrals, so no Bochner junk
value is used for non-integrable `X`. -/
open MeasureTheory Filter
open scoped ENNReal Topology NNReal
noncomputable section
namespace ProSto.Basics

/-- `E(|X| 1_{|X| ≥ R})`, as an element of `[0,∞]`. -/
def sourceAbsTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, {ω | R ≤ |X ω|}.indicator (fun ω => ‖X ω‖ₑ) ω ∂μ

theorem sourceAbsTail_pointwise_tendsto (X : ℝ) :
    Tendsto (fun R : ℝ => {x : ℝ | R ≤ |x|}.indicator (fun x => ‖x‖ₑ) X) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop |X|] with R hR
  have : X ∉ {x : ℝ | R ≤ |x|} := by simp only [Set.mem_ofPred_eq, not_le]; exact hR
  simp [Set.indicator_of_notMem this]

/-- Line 660–662: for a real random variable `X`,
`X ∈ L¹ ⟺ lim_{R→+∞} E(|X| 1_{|X| ≥ R}) = 0`. -/
theorem source_integrable_iff_abs_tail_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X) :
    Integrable X P ↔ Tendsto (sourceAbsTail P X) atTop (𝓝 0) := by
  have hmeasR (R : ℝ) : Measurable ({ω | R ≤ |X ω|}.indicator (fun ω => ‖X ω‖ₑ)) :=
    hX.enorm.indicator (measurableSet_le measurable_const hX.abs)
  constructor
  · intro hi
    have h := tendsto_lintegral_filter_of_dominated_convergence (μ := P) (l := (atTop : Filter ℝ))
      (F := fun R ω => {ω | R ≤ |X ω|}.indicator (fun ω => ‖X ω‖ₑ) ω) (f := fun _ => 0)
      (fun ω => ‖X ω‖ₑ) (Eventually.of_forall hmeasR)
      (Eventually.of_forall fun R => ae_of_all _ fun ω =>
        Set.indicator_le_self _ (fun ω => ‖X ω‖ₑ) ω)
      hi.2.ne (ae_of_all _ fun ω => by
        simpa [Set.indicator] using sourceAbsTail_pointwise_tendsto (X ω))
    rw [lintegral_zero] at h; exact h
  · intro h
    obtain ⟨R, hR⟩ := (h.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ≥0∞) < 1))).exists
    refine ⟨hX.aestronglyMeasurable, ?_⟩
    have hpt : ∀ ω, ‖X ω‖ₑ ≤ ENNReal.ofReal R +
        {ω | R ≤ |X ω|}.indicator (fun ω => ‖X ω‖ₑ) ω := by
      intro ω
      by_cases hω : R ≤ |X ω|
      · rw [Set.indicator_of_mem (by exact hω)]; exact le_add_self
      · rw [Set.indicator_of_notMem (by exact hω), add_zero]
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (le_of_not_ge hω)
    calc ∫⁻ ω, ‖X ω‖ₑ ∂P ≤ ∫⁻ ω, (ENNReal.ofReal R +
          {ω | R ≤ |X ω|}.indicator (fun ω => ‖X ω‖ₑ) ω) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal R + sourceAbsTail P X R := by
          rw [lintegral_add_left measurable_const]; simp [sourceAbsTail]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hR.trans ENNReal.one_lt_top⟩

/-- Line 666–667, property (i) (the definition):
`lim_{R→+∞} sup_{i∈I} E(|X_i| 1_{|X_i| ≥ R}) = 0`. -/
def SourceUIDefinition {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ι → Ω → ℝ) : Prop :=
  Tendsto (fun R : ℝ => ⨆ i, sourceAbsTail μ (X i) R) atTop (𝓝 0)

theorem sourceAbsTail_le_uiTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    (R0 : ℝ≥0) (R : ℝ) (h : (R0:ℝ) ≤ R) :
    sourceAbsTail μ X R ≤ uiTail μ (fun ω => ‖X ω‖₊) R0 := by
  unfold sourceAbsTail uiTail
  apply lintegral_mono
  intro ω
  by_cases hω : R ≤ |X ω|
  · have : R0 ≤ ‖X ω‖₊ := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]; linarith
    dsimp only; rw [Set.indicator_of_mem (by exact hω), ite_eq_left this, enorm_eq_nnnorm]
  · rw [Set.indicator_of_notMem (by exact hω)]; exact bot_le

theorem uiTail_le_sourceAbsTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    (R : ℝ) : uiTail μ (fun ω => ‖X ω‖₊) R.toNNReal ≤ sourceAbsTail μ X R := by
  unfold sourceAbsTail uiTail
  apply lintegral_mono
  intro ω
  by_cases hω : R.toNNReal ≤ ‖X ω‖₊
  · have : R ≤ |X ω| := by
      rw [Real.toNNReal_le_iff_le_coe, coe_nnnorm, Real.norm_eq_abs] at hω; exact hω
    dsimp only; rw [ite_eq_left hω, Set.indicator_of_mem (by exact this), enorm_eq_nnnorm]
  · dsimp only; rw [ite_eq_right hω]; exact bot_le

/-- The source definition (i) agrees with the project's accepted tail
formulation `IsUniformlyIntegrable` (used by the accepted theorem
`uniformIntegrability_source_criteria`). No measurability or integrability is
needed for this equivalence. -/
theorem sourceUIDefinition_iff_isUniformlyIntegrable {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ι → Ω → ℝ) :
    SourceUIDefinition μ X ↔ IsUniformlyIntegrable μ (fun i ω => ‖X i ω‖₊) := by
  unfold SourceUIDefinition IsUniformlyIntegrable
  rw [ENNReal.tendsto_nhds_zero]
  constructor
  · intro h ε hε
    obtain ⟨R, hR⟩ := (h (ε:ℝ≥0∞) (by exact_mod_cast hε)).exists
    exact ⟨R.toNNReal, fun i => (uiTail_le_sourceAbsTail μ (X i) R).trans
      ((le_iSup (fun i => sourceAbsTail μ (X i) R) i).trans hR)⟩
  · intro h ε hε
    by_cases htop : ε = ⊤
    · exact Eventually.of_forall fun _ => htop ▸ le_top
    obtain ⟨R0, hR0⟩ := h ε.toNNReal (ENNReal.toNNReal_pos hε.ne' htop)
    filter_upwards [eventually_ge_atTop (R0:ℝ)] with R hR
    refine iSup_le fun i => (sourceAbsTail_le_uiTail μ (X i) R0 R hR).trans ?_
    exact (hR0 i).trans (by rw [ENNReal.coe_toNNReal htop])

/-- The source definition (i) agrees, for a measurable real family on a
probability space, with Mathlib's `UniformIntegrable X 1`. -/
theorem sourceUIDefinition_iff_uniformIntegrable {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    SourceUIDefinition μ X ↔ UniformIntegrable X 1 μ := by
  have key (i : ι) (C : ℝ≥0) :
      eLpNorm ({x | C ≤ ‖X i x‖₊}.indicator (X i)) 1 μ = uiTail μ (fun ω => ‖X i ω‖₊) C := by
    rw [eLpNorm_one_eq_lintegral_enorm ((hX i).indicator
      (measurableSet_le measurable_const (hX i).nnnorm)).aestronglyMeasurable]
    unfold uiTail
    congr 1; funext ω
    by_cases hω : C ≤ ‖X i ω‖₊
    · rw [Set.indicator_of_mem (by exact hω), ite_eq_left hω, enorm_eq_nnnorm]
    · rw [Set.indicator_of_notMem (by exact hω), ite_eq_right hω]; simp
  rw [sourceUIDefinition_iff_isUniformlyIntegrable, uniformIntegrable_iff le_rfl ENNReal.one_ne_top]
  simp only [key]
  constructor
  · intro h
    refine ⟨fun i => (hX i).aestronglyMeasurable, fun ε hε => ?_⟩
    by_cases htop : ε = ⊤
    · exact ⟨0, fun _ => htop ▸ le_top⟩
    obtain ⟨R, hR⟩ := h ε.toNNReal (ENNReal.toNNReal_pos hε.ne' htop)
    exact ⟨R, fun i => (hR i).trans (by rw [ENNReal.coe_toNNReal htop])⟩
  · intro h ε hε
    exact h.2 ε (by exact_mod_cast hε)

/-- Line 667–668 ("Voici une version uniforme pour les familles de v.a."):
the family property (i) is a uniform version of the single-variable
criterion: for a one-element family it is exactly integrability. -/
theorem sourceUIDefinition_singleton_iff_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X) :
    SourceUIDefinition P (fun _ : Unit => X) ↔ Integrable X P := by
  unfold SourceUIDefinition
  simp only [iSup_const]
  exact (source_integrable_iff_abs_tail_tendsto_zero P X hX).symm

end ProSto.Basics
