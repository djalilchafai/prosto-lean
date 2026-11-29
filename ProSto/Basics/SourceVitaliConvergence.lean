import ProSto.Basics.CVduiSourceTheorem
import ProSto.Basics.CVduiDirect
import ProSto.Basics.CVduiConverse
import ProSto.Basics.CVduiLpConverse
import ProSto.Basics.CVduiLpErrorUniformIntegrability
import ProSto.Basics.UniformIntegrabilitySourceTheorem
import ProSto.Basics.SourceIntegrabilityTails
import ProSto.Basics.SourceConvergenceModeDefinitions

/-! # Vitali's improved dominated convergence theorem `cvdui`

Source: `ch-rappels.tex`, lines 882–952 (commented Fatou paragraph, theorem
`cvdui`, the remark after it, and its proof). Uniform integrability is the
source definition (i), `SourceUIDefinition` (`lim_R sup_i E(|X_i| 1_{|X_i|≥R}) = 0`,
with extended expectations); convergence in probability is the source
definition `SourceProbabilityConverges`; `Lᵖ` membership and convergence are
Mathlib's `MemLp` and `eLpNorm`. The sequences are indexed by `ℕ` (a shift of
the source's `n ≥ 1`). The thin endpoints below reuse the accepted modules
`CVduiSourceTheorem`, `CVduiDirect`, `CVduiConverse`, `CVduiLpConverse`,
`CVduiLpErrorUniformIntegrability`, `UniformIntegrabilitySourceTheorem`. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
noncomputable section
namespace ProSto.Basics

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Bridges between the source definition and the project encodings -/

theorem source_vitali_nnnorm_abs_rpow (x p : ℝ) : ‖|x| ^ p‖₊ = ‖x‖₊ ^ p := by
  apply NNReal.eq
  rw [coe_nnnorm, NNReal.coe_rpow, coe_nnnorm, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]

/-- `(|X_i|^p)` is u.i. in the source sense iff the NNReal powers are u.i. -/
theorem source_vitali_ui_rpow_iff {ι : Type*} (μ : Measure Ω) (X : ι → Ω → ℝ) (p : ℝ) :
    SourceUIDefinition μ (fun i ω => |X i ω| ^ p) ↔
      IsUniformlyIntegrable μ (fun i ω => ‖X i ω‖₊ ^ p) := by
  rw [sourceUIDefinition_iff_isUniformlyIntegrable]
  simp only [source_vitali_nnnorm_abs_rpow]

/-- The source u.i. definition is the epsilon–delta criterion (with the
uniform first-moment bound), for a measurable real family on a probability space. -/
theorem source_vitali_ui_iff_epsDelta {ι : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    SourceUIDefinition μ X ↔ HasUniformAbsoluteContinuity μ (fun i ω => ‖X i ω‖₊) := by
  rw [sourceUIDefinition_iff_isUniformlyIntegrable]
  exact (uniformIntegrability_source_criteria μ X hX).1

theorem source_vitali_rpow_ui_iff_epsDelta {ι : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) {p : ℝ} (hp : 0 ≤ p) :
    SourceUIDefinition μ (fun i ω => |X i ω| ^ p) ↔
      HasUniformAbsoluteContinuity μ (fun i ω => ‖X i ω‖₊ ^ p) := by
  rw [source_vitali_ui_rpow_iff]
  exact (uniformAbsoluteContinuity_iff_source_tails μ _ fun i =>
    (NNReal.continuous_rpow_const hp).measurable.comp (measurable_nnnorm.comp (hX i))).symm

/-- Fatou chain along an arbitrary index map `φ`, for an a.s. convergent
`(X_{φ(k)})`: `E|X| = E liminf |X_{φ(k)}| ≤ liminf E|X_{φ(k)}| ≤ sup_n E|X_n|`. -/
theorem source_vitali_fatou_chain (μ : Measure Ω) (Xn : ℕ → Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (X : Ω → ℝ) (φ : ℕ → ℕ)
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun k => Xn (φ k) ω) atTop (𝓝 (X ω))) :
    ∫⁻ ω, ‖X ω‖ₑ ∂μ = ∫⁻ ω, liminf (fun k => ‖Xn (φ k) ω‖ₑ) atTop ∂μ ∧
    ∫⁻ ω, liminf (fun k => ‖Xn (φ k) ω‖ₑ) atTop ∂μ ≤
      liminf (fun k => ∫⁻ ω, ‖Xn (φ k) ω‖ₑ ∂μ) atTop ∧
    liminf (fun k => ∫⁻ ω, ‖Xn (φ k) ω‖ₑ ∂μ) atTop ≤ ⨆ n, ∫⁻ ω, ‖Xn n ω‖ₑ ∂μ := by
  refine ⟨?_, lintegral_liminf_le fun k => (hXn (φ k)).enorm, ?_⟩
  · apply lintegral_congr_ae
    filter_upwards [hae] with ω hω
    exact ((continuous_enorm.tendsto (X ω)).comp hω).liminf_eq.symm
  · exact liminf_le_of_frequently_le' (Frequently.of_forall fun k =>
      le_iSup (fun n => ∫⁻ ω, ‖Xn n ω‖ₑ ∂μ) (φ k))

/-- A source u.i. family on a probability space is bounded in `L¹`. -/
theorem source_vitali_ui_bounded (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXn : ∀ n, Measurable (Xn n)) (hUI : SourceUIDefinition μ Xn) :
    (⨆ n, ∫⁻ ω, ‖Xn n ω‖ₑ ∂μ) < ∞ := by
  obtain ⟨⟨C, hC, hb⟩, _⟩ := (source_vitali_ui_iff_epsDelta μ Xn hXn).mp hUI
  exact lt_of_le_of_lt (iSup_le fun n => by simpa only [enorm_eq_nnnorm] using hb n) hC

/-! ### Commented paragraph, lines 882–892 -/

/-- ch-rappels.tex:882–892 (commented): if `(Xₙ)` is u.i. and `Xₙ → X` a.s.
then `X ∈ L¹`, by Fatou:
`E|X| = E liminf |Xₙ| ≤ liminf E|Xₙ| ≤ sup E|Xₙ| < ∞`. -/
theorem source_archived_ui_ae_limit_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXn : ∀ n, Measurable (Xn n)) (X : Ω → ℝ) (hX : Measurable X)
    (hUI : SourceUIDefinition μ Xn)
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun n => Xn n ω) atTop (𝓝 (X ω))) :
    ∫⁻ ω, ‖X ω‖ₑ ∂μ = ∫⁻ ω, liminf (fun n => ‖Xn n ω‖ₑ) atTop ∂μ ∧
    ∫⁻ ω, liminf (fun n => ‖Xn n ω‖ₑ) atTop ∂μ ≤
      liminf (fun n => ∫⁻ ω, ‖Xn n ω‖ₑ ∂μ) atTop ∧
    liminf (fun n => ∫⁻ ω, ‖Xn n ω‖ₑ ∂μ) atTop ≤ ⨆ n, ∫⁻ ω, ‖Xn n ω‖ₑ ∂μ ∧
    (⨆ n, ∫⁻ ω, ‖Xn n ω‖ₑ ∂μ) < ∞ ∧ Integrable X μ := by
  obtain ⟨h1, h2, h3⟩ := source_vitali_fatou_chain μ Xn hXn X id hae
  have hb := source_vitali_ui_bounded μ Xn hXn hUI
  exact ⟨h1, h2, h3, hb, hX.aestronglyMeasurable,
    lt_of_le_of_lt (h1.le.trans (h2.trans h3)) hb⟩

/-! ### Theorem `cvdui`, lines 894–909 -/

/-- First display of `cvdui`: for `(Xₙ) ⊂ L¹` and any random variable `X`,
`X ∈ L¹ ∧ Xₙ → X in L¹ ⟺ Xₙ → X in probability ∧ (Xₙ) u.i.` -/
theorem source_cvdui_L1 (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXn : ∀ n, Measurable (Xn n)) (hInt : ∀ n, Integrable (Xn n) μ)
    (X : Ω → ℝ) (hX : Measurable X) :
    (Integrable X μ ∧ Tendsto (fun n => eLpNorm (Xn n - X) 1 μ) atTop (𝓝 0)) ↔
      (SourceProbabilityConverges μ Xn X ∧ SourceUIDefinition μ Xn) := by
  rw [(source_probability_convergence_definition μ Xn X).1,
    sourceUIDefinition_iff_isUniformlyIntegrable]
  exact cvdui_source_L1 μ Xn hXn X hX hInt

/-- Second display of `cvdui`: for real `p ≥ 1`, `(Xₙ) ⊂ Lᵖ` and any random
variable `X`, `X ∈ Lᵖ ∧ Xₙ → X in Lᵖ ⟺ Xₙ → X in probability ∧ (|Xₙ|ᵖ) u.i.` -/
theorem source_cvdui_Lp (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXn : ∀ n, Measurable (Xn n)) (X : Ω → ℝ) (hX : Measurable X)
    (p : ℝ) (hp : 1 ≤ p) (hMem : ∀ n, MemLp (Xn n) (ENNReal.ofReal p) μ) :
    (MemLp X (ENNReal.ofReal p) μ ∧
      Tendsto (fun n => eLpNorm (Xn n - X) (ENNReal.ofReal p) μ) atTop (𝓝 0)) ↔
      (SourceProbabilityConverges μ Xn X ∧ SourceUIDefinition μ (fun n ω => |Xn n ω| ^ p)) := by
  rw [(source_probability_convergence_definition μ Xn X).1, source_vitali_ui_rpow_iff]
  exact cvdui_source_Lp_tails μ Xn hXn X hX p hp hMem

/-! ### Remark after `cvdui`, lines 911–912 -/

/-- Lines 911–912: `(Xₙ)` is u.i. when `sup_n |Xₙ| ≤ X` with `X ∈ L¹`
(domination only needed almost surely; arbitrary index set). -/
theorem source_dominated_family_ui {ι : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ι → Ω → ℝ) (X : Ω → ℝ) (hX : Measurable X) (hXint : Integrable X μ)
    (hdom : ∀ᵐ ω ∂μ, ∀ i, |Xn i ω| ≤ X ω) : SourceUIDefinition μ Xn := by
  have hT := (source_integrable_iff_abs_tail_tendsto_zero μ X hX).mp hXint
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => zero_le)
    fun R => iSup_le fun i => ?_
  unfold sourceAbsTail
  apply lintegral_mono_ae
  filter_upwards [hdom] with ω hω
  by_cases h : R ≤ |Xn i ω|
  · have hX' : |Xn i ω| ≤ |X ω| := (hω i).trans (le_abs_self _)
    rw [Set.indicator_of_mem (show ω ∈ {ω | R ≤ |Xn i ω|} from h),
      Set.indicator_of_mem (show ω ∈ {ω | R ≤ |X ω|} from h.trans hX')]
    simpa only [← ofReal_norm, Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hX'
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | R ≤ |Xn i ω|} from h)]
    exact zero_le

/-- Consequence stated by the remark ("améliore le théorème de convergence
dominée"): domination by `Y ∈ L¹` and convergence in probability give
`X ∈ L¹` and `L¹` convergence, via `cvdui`. -/
theorem source_cvdui_improves_dominated (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXn : ∀ n, Measurable (Xn n)) (X : Ω → ℝ) (hX : Measurable X)
    (Y : Ω → ℝ) (hY : Measurable Y) (hYint : Integrable Y μ)
    (hdom : ∀ᵐ ω ∂μ, ∀ n, |Xn n ω| ≤ Y ω) (hprob : SourceProbabilityConverges μ Xn X) :
    Integrable X μ ∧ Tendsto (fun n => eLpNorm (Xn n - X) 1 μ) atTop (𝓝 0) := by
  have hInt (n : ℕ) : Integrable (Xn n) μ := by
    refine hYint.mono' (hXn n).aestronglyMeasurable ?_
    filter_upwards [hdom] with ω hω
    simpa only [Real.norm_eq_abs] using hω n
  exact (source_cvdui_L1 μ Xn hXn hInt X hX).mpr
    ⟨hprob, source_dominated_family_ui μ Xn Y hY hYint hdom⟩

/-! ### Proof of `cvdui`, lines 917–952 -/

/-- Lines 917–921: if `X ∈ L¹` and `Xₙ → X` in `L¹`, then the Markov bound
holds, `Xₙ → X` in probability, and `(Xₙ)_{n} ∪ {X}` is u.i. (index `none`
is `X`, index `some n` is `Xₙ`). -/
theorem source_cvdui_proof_direct (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXn : ∀ n, Measurable (Xn n)) (hInt : ∀ n, Integrable (Xn n) μ)
    (X : Ω → ℝ) (hX : Measurable X) (hXint : Integrable X μ)
    (hL1 : Tendsto (fun n => eLpNorm (Xn n - X) 1 μ) atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → ∀ n, ε * μ.real {ω | ε ≤ |Xn n ω - X ω|} ≤ ∫ ω, |Xn n ω - X ω| ∂μ) ∧
    SourceProbabilityConverges μ Xn X ∧
    SourceUIDefinition μ (fun i : Option ℕ => i.elim X Xn) := by
  refine ⟨fun ε _ n => mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => abs_nonneg _) ((hInt n).sub hXint).abs ε,
    ((source_cvdui_L1 μ Xn hXn hInt X hX).mp ⟨hXint, hL1⟩).1, ?_⟩
  have hL1' : Tendsto (fun n => ∫⁻ ω, (‖Xn n ω - X ω‖₊ : ℝ≥0∞) ∂μ) atTop (𝓝 0) := by
    refine hL1.congr fun n => ?_
    rw [eLpNorm_one_eq_lintegral_enorm ((hXn n).sub hX).aestronglyMeasurable]
    simp only [Pi.sub_apply, enorm_eq_nnnorm]
  have h := (CVduiDirect.tendsto_probability_and_union_UI_of_tendsto_l1
    Xn hXn hInt X hX hXint hL1').2
  rw [source_vitali_ui_iff_epsDelta μ _ (fun i => by cases i <;> simp [hX, hXn])]
  convert h using 3 with i ω
  cases i <;> rfl

/-- Lines 923–933: convergence in probability and u.i. give `L¹`-boundedness,
an a.s. convergent subsequence (Borel–Cantelli), the Fatou chain
`E|X| = E liminf |X_{φ(n)}| ≤ liminf E|X_{φ(n)}| ≤ sup E|Xₙ| < ∞`, so `X ∈ L¹`. -/
theorem source_cvdui_proof_converse_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXn : ∀ n, Measurable (Xn n)) (X : Ω → ℝ) (hX : Measurable X)
    (hprob : SourceProbabilityConverges μ Xn X) (hUI : SourceUIDefinition μ Xn) :
    (⨆ n, ∫⁻ ω, ‖Xn n ω‖ₑ ∂μ) < ∞ ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k => Xn (φ k) ω) atTop (𝓝 (X ω))) ∧
      ∫⁻ ω, ‖X ω‖ₑ ∂μ = ∫⁻ ω, liminf (fun k => ‖Xn (φ k) ω‖ₑ) atTop ∂μ ∧
      ∫⁻ ω, liminf (fun k => ‖Xn (φ k) ω‖ₑ) atTop ∂μ ≤
        liminf (fun k => ∫⁻ ω, ‖Xn (φ k) ω‖ₑ ∂μ) atTop ∧
      liminf (fun k => ∫⁻ ω, ‖Xn (φ k) ω‖ₑ ∂μ) atTop ≤ ⨆ n, ∫⁻ ω, ‖Xn n ω‖ₑ ∂μ) ∧
    Integrable X μ := by
  have hb := source_vitali_ui_bounded μ Xn hXn hUI
  obtain ⟨φ, hφ, hae⟩ := exists_strictMono_subsequence_tendsto_ae_of_tendsto_probability μ Xn X
    ((source_probability_convergence_definition μ Xn X).1.mp hprob)
  obtain ⟨h1, h2, h3⟩ := source_vitali_fatou_chain μ Xn hXn X φ hae
  exact ⟨hb, ⟨φ, hφ, hae, h1, h2, h3⟩, hX.aestronglyMeasurable,
    lt_of_le_of_lt (h1.le.trans (h2.trans h3)) hb⟩

/-- Lines 934–943: `(Xₙ - X)` is u.i.; for every `ε > 0` and `n` large,
`E|Xₙ-X| = E(|Xₙ-X| 1_{|Xₙ-X|≥ε}) + E(|Xₙ-X| 1_{|Xₙ-X|<ε}) ≤ 2ε`
(each piece `≤ ε`); hence `Xₙ → X` in `L¹`. -/
theorem source_cvdui_proof_converse_L1 (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXn : ∀ n, Measurable (Xn n)) (X : Ω → ℝ) (hX : Measurable X)
    (hprob : SourceProbabilityConverges μ Xn X) (hUI : SourceUIDefinition μ Xn) :
    SourceUIDefinition μ (fun n => Xn n - X) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∫⁻ ω, ‖Xn n ω - X ω‖ₑ ∂μ =
        ∫⁻ ω, {ω | ε ≤ |Xn n ω - X ω|}.indicator (fun ω => ‖Xn n ω - X ω‖ₑ) ω ∂μ +
        ∫⁻ ω, {ω | |Xn n ω - X ω| < ε}.indicator (fun ω => ‖Xn n ω - X ω‖ₑ) ω ∂μ ∧
      ∫⁻ ω, {ω | ε ≤ |Xn n ω - X ω|}.indicator (fun ω => ‖Xn n ω - X ω‖ₑ) ω ∂μ ≤
        ENNReal.ofReal ε ∧
      ∫⁻ ω, {ω | |Xn n ω - X ω| < ε}.indicator (fun ω => ‖Xn n ω - X ω‖ₑ) ω ∂μ ≤
        ENNReal.ofReal ε ∧
      ∫⁻ ω, ‖Xn n ω - X ω‖ₑ ∂μ ≤ 2 * ENNReal.ofReal ε) ∧
    Tendsto (fun n => eLpNorm (Xn n - X) 1 μ) atTop (𝓝 0) := by
  classical
  have hXint := (source_cvdui_proof_converse_integrable μ Xn hXn X hX hprob hUI).2.2
  have hHAC := (source_vitali_ui_iff_epsDelta μ Xn hXn).mp hUI
  have hXb : ∃ C : ℝ≥0∞, C < ∞ ∧ ∫⁻ ω, (‖X ω‖₊ : ℝ≥0∞) ∂μ ≤ C :=
    ⟨_, by simpa only [HasFiniteIntegral, enorm_eq_nnnorm] using hXint.2, le_rfl⟩
  have hD := CVduiRealDifferenceUI.hasUniformAbsoluteContinuity_real_error Xn hXn hHAC X hX hXb
  have hprob' := (source_probability_convergence_definition μ Xn X).1.mp hprob
  have hDmeas (n : ℕ) : Measurable (Xn n - X) := (hXn n).sub hX
  refine ⟨(source_vitali_ui_iff_epsDelta μ _ hDmeas).mpr hD, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := hD.2 ε.toNNReal (Real.toNNReal_pos.mpr hε)
    filter_upwards [(ENNReal.tendsto_nhds_zero.mp (hprob' ε hε)) δ hδ] with n hn
    set d : Ω → ℝ := fun ω => Xn n ω - X ω with hd
    have hdm : Measurable d := (hXn n).sub hX
    have hA : MeasurableSet {ω | ε ≤ |d ω|} := measurableSet_le measurable_const hdm.abs
    have hsplit : ∫⁻ ω, ‖d ω‖ₑ ∂μ =
        ∫⁻ ω, {ω | ε ≤ |d ω|}.indicator (fun ω => ‖d ω‖ₑ) ω ∂μ +
        ∫⁻ ω, {ω | |d ω| < ε}.indicator (fun ω => ‖d ω‖ₑ) ω ∂μ := by
      rw [← lintegral_add_left (hdm.enorm.indicator hA)]
      apply lintegral_congr
      intro ω
      by_cases h : ε ≤ |d ω|
      · rw [Set.indicator_of_mem (show ω ∈ {ω | ε ≤ |d ω|} from h),
          Set.indicator_of_notMem (show ω ∉ {ω | |d ω| < ε} from not_lt.mpr h), add_zero]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | ε ≤ |d ω|} from h),
          Set.indicator_of_mem (show ω ∈ {ω | |d ω| < ε} from not_le.mp h), zero_add]
    have hbig : ∫⁻ ω, {ω | ε ≤ |d ω|}.indicator (fun ω => ‖d ω‖ₑ) ω ∂μ ≤ ENNReal.ofReal ε := by
      have h := hsmall _ hn n
      unfold uiEventMoment at h
      refine le_of_eq_of_le ?_ h
      apply lintegral_congr
      intro ω
      by_cases hω : ε ≤ |d ω|
      · rw [Set.indicator_of_mem (show ω ∈ {ω | ε ≤ |d ω|} from hω),
          ite_eq_left (show ω ∈ {ω | ε ≤ |Xn n ω - X ω|} from hω)]
        exact enorm_eq_nnnorm _
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | ε ≤ |d ω|} from hω),
          ite_eq_right (show ω ∉ {ω | ε ≤ |Xn n ω - X ω|} from hω)]
    have hsmallpart : ∫⁻ ω, {ω | |d ω| < ε}.indicator (fun ω => ‖d ω‖ₑ) ω ∂μ ≤
        ENNReal.ofReal ε := by
      calc ∫⁻ ω, {ω | |d ω| < ε}.indicator (fun ω => ‖d ω‖ₑ) ω ∂μ
          ≤ ∫⁻ _, ENNReal.ofReal ε ∂μ := by
            apply lintegral_mono
            intro ω
            by_cases h : |d ω| < ε
            · rw [Set.indicator_of_mem (show ω ∈ {ω | |d ω| < ε} from h),
                ← ofReal_norm, Real.norm_eq_abs]
              exact ENNReal.ofReal_le_ofReal h.le
            · rw [Set.indicator_of_notMem (show ω ∉ {ω | |d ω| < ε} from h)]
              exact zero_le
        _ = ENNReal.ofReal ε := by simp
    refine ⟨hsplit, hbig, hsmallpart, ?_⟩
    rw [hsplit, two_mul]
    exact add_le_add hbig hsmallpart
  · have h := CVduiRealDifferenceUI.tendsto_integral_abs_real_error_of_UI_and_probability
      Xn hXn hHAC X hX hXb hprob'
    refine h.congr fun n => ?_
    rw [eLpNorm_one_eq_lintegral_enorm ((hXn n).sub hX).aestronglyMeasurable]
    simp only [Pi.sub_apply, enorm_eq_nnnorm]

/-- Lines 945–952, the `Lᵖ` version of the proof. Direct part: `X ∈ Lᵖ` and
`Lᵖ` convergence give convergence in probability and u.i. of `(|Xₙ|ᵖ)`.
Converse part: convergence in probability and u.i. of `(|Xₙ|ᵖ)` give
`X ∈ Lᵖ`, `|Xₙ-X|ᵖ → 0` in probability, `(|Xₙ-X|ᵖ)` u.i., `|Xₙ-X|ᵖ → 0` in
`L¹`, i.e. `Xₙ → X` in `Lᵖ`. -/
theorem source_cvdui_proof_Lp (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXn : ∀ n, Measurable (Xn n)) (X : Ω → ℝ) (hX : Measurable X)
    (p : ℝ) (hp : 1 ≤ p) (hMem : ∀ n, MemLp (Xn n) (ENNReal.ofReal p) μ) :
    ((MemLp X (ENNReal.ofReal p) μ ∧
        Tendsto (fun n => eLpNorm (Xn n - X) (ENNReal.ofReal p) μ) atTop (𝓝 0)) →
      SourceProbabilityConverges μ Xn X ∧ SourceUIDefinition μ (fun n ω => |Xn n ω| ^ p)) ∧
    (SourceProbabilityConverges μ Xn X → SourceUIDefinition μ (fun n ω => |Xn n ω| ^ p) →
      MemLp X (ENNReal.ofReal p) μ ∧
      SourceProbabilityConverges μ (fun n ω => |Xn n ω - X ω| ^ p) (fun _ => 0) ∧
      SourceUIDefinition μ (fun n ω => |Xn n ω - X ω| ^ p) ∧
      Tendsto (fun n => eLpNorm (fun ω => |Xn n ω - X ω| ^ p) 1 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (Xn n - X) (ENNReal.ofReal p) μ) atTop (𝓝 0)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hiff := source_cvdui_Lp μ Xn hXn X hX p hp hMem
  refine ⟨hiff.mp, fun hprob hUI => ?_⟩
  obtain ⟨hXm, hconv⟩ := hiff.mpr ⟨hprob, hUI⟩
  have hHAC := (source_vitali_rpow_ui_iff_epsDelta μ Xn hXn hp0.le).mp hUI
  have hprob' := (source_probability_convergence_definition μ Xn X).1.mp hprob
  obtain ⟨hXfin, hmom⟩ := CVduiLpConverse.finite_moment_and_error_moments_tendsto_zero
    Xn hXn hp hHAC X hX hprob'
  have hXpow : ∫⁻ ω, ((‖X ω‖₊ ^ p : ℝ≥0) : ℝ≥0∞) ∂μ < ∞ := by
    simpa only [ENNReal.coe_rpow_of_nonneg _ hp0.le] using hXfin
  have hDUI := CVduiLpErrorUniformIntegrability.powered_real_errors_haveUniformAbsoluteContinuity
    Xn hXn hp hHAC X hX hXpow
  have hDmeas (n : ℕ) : Measurable (fun ω => Xn n ω - X ω) := (hXn n).sub hX
  refine ⟨hXm, ?_, ?_, ?_, hconv⟩
  · -- `{ε ≤ |d|^p} ⊆ {ε^(1/p) ≤ |d|}`
    intro ε hε
    have hη : 0 < ε ^ p⁻¹ := Real.rpow_pos_of_pos hε _
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) (hprob (ε ^ p⁻¹) hη)
    refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)] at hω
    have := Real.rpow_le_rpow hε.le hω (inv_nonneg.mpr hp0.le)
    rwa [Real.rpow_rpow_inv (abs_nonneg _) hp0.ne'] at this
  · exact (source_vitali_rpow_ui_iff_epsDelta μ (fun n ω => Xn n ω - X ω) hDmeas hp0.le).mpr hDUI
  · refine hmom.congr fun n => ?_
    rw [eLpNorm_one_eq_lintegral_enorm (show AEStronglyMeasurable
      (fun ω => |Xn n ω - X ω| ^ p) μ from
        (((hXn n).sub hX).abs.pow_const p).aestronglyMeasurable)]
    apply lintegral_congr
    intro ω
    rw [enorm_eq_nnnorm, source_vitali_nnnorm_abs_rpow, ENNReal.coe_rpow_of_nonneg _ hp0.le]

/-! ### Remark "Variables aléatoires ou lois", lines 955–972 -/

/-- Law-space tail `∫_{|x|≥R} |x| dν(x)`. -/
theorem source_law_tail_eq (μ : Measure Ω) (Y : Ω → ℝ) (hY : Measurable Y) (R : ℝ) :
    sourceAbsTail μ Y R = ∫⁻ x in {x : ℝ | R ≤ |x|}, ‖x‖ₑ ∂(μ.map Y) := by
  have hS : MeasurableSet {x : ℝ | R ≤ |x|} := measurableSet_le measurable_const measurable_abs
  rw [← lintegral_indicator hS, lintegral_map (measurable_enorm.indicator hS) hY]
  rfl

/-- Lines 955–960 and item (i): for measurable real variables, u.i. reads
`lim_{R→∞} sup_i ∫_{|x|≥R} |x| dμ_i(x) = 0` with `μ_i` the law of `X_i`. -/
theorem source_ui_law_definition {ι : Type*} (μ : Measure Ω) (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) :
    SourceUIDefinition μ X ↔
      Tendsto (fun R : ℝ => ⨆ i, ∫⁻ x in {x : ℝ | R ≤ |x|}, ‖x‖ₑ ∂(μ.map (X i))) atTop (𝓝 0) := by
  unfold SourceUIDefinition
  simp only [source_law_tail_eq μ _ (hX _)]

/-- Lines 956–957: being u.i. is a property of the family of laws. -/
theorem source_ui_depends_only_on_laws {ι Ω' : Type*} [MeasurableSpace Ω']
    (μ : Measure Ω) (μ' : Measure Ω') (X : ι → Ω → ℝ) (Y : ι → Ω' → ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hlaw : ∀ i, μ.map (X i) = μ'.map (Y i)) :
    SourceUIDefinition μ X ↔ SourceUIDefinition μ' Y := by
  rw [source_ui_law_definition μ X hX, source_ui_law_definition μ' Y hY]
  simp only [hlaw]

/-- Item (ii) in law space, with sets `B_i` depending on `i`. -/
def SourceLawEpsDelta {ι : Type*} (ν : ι → Measure ℝ) : Prop :=
  (⨆ i, ∫⁻ x, ‖x‖ₑ ∂(ν i)) < ∞ ∧
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ B : ι → Set ℝ, (∀ i, MeasurableSet (B i)) →
    (⨆ i, ν i (B i)) ≤ ENNReal.ofReal δ →
      (⨆ i, ∫⁻ x in B i, ‖x‖ₑ ∂(ν i)) ≤ ENNReal.ofReal ε

/-- Item (iii) in law space, literally: `φ : ℝ₊ → ℝ₊` is NOT assumed
measurable; `∫ φ(|x|) dμ_i` is then Lean's `lintegral`, i.e. the lower
integral (supremum of integrals of measurable simple minorants). -/
def SourceLawValleePoussin {ι : Type*} (ν : ι → Measure ℝ) : Prop :=
  ∃ φ : ℝ≥0 → ℝ≥0, Tendsto (fun x => φ x / x) atTop atTop ∧
    (⨆ i, ∫⁻ x, (φ ‖x‖₊ : ℝ≥0∞) ∂(ν i)) < ∞

private theorem law_tail_tendsto_of_eventually {ι : Type*} (T : ℝ → ι → ℝ≥0∞)
    (h : ∀ e : ℝ≥0∞, 0 < e → e ≠ ∞ → ∃ R0 : ℝ, ∀ R, R0 ≤ R → ∀ i, T R i ≤ e) :
    Tendsto (fun R => ⨆ i, T R i) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  by_cases htop : e = ∞
  · exact Eventually.of_forall fun _ => htop ▸ le_top
  obtain ⟨R0, hR0⟩ := h e he htop
  filter_upwards [eventually_ge_atTop R0] with R hR
  exact iSup_le (hR0 R hR)

/-- (ii) in law space implies (i) in law space (Markov). -/
theorem source_law_epsDelta_implies_tail {ι : Type*} (ν : ι → Measure ℝ)
    (h : SourceLawEpsDelta ν) :
    Tendsto (fun R : ℝ => ⨆ i, ∫⁻ x in {x : ℝ | R ≤ |x|}, ‖x‖ₑ ∂(ν i)) atTop (𝓝 0) := by
  obtain ⟨hC, hed⟩ := h
  set C := ⨆ i, ∫⁻ x, ‖x‖ₑ ∂(ν i)
  apply law_tail_tendsto_of_eventually
  intro e he htop
  obtain ⟨δ, hδ, hB⟩ := hed e.toReal (ENNReal.toReal_pos he.ne' htop)
  set R0 : ℝ := C.toReal / δ + 1
  have hR0 : 0 < R0 := by positivity
  refine ⟨R0, fun R hR i => ?_⟩
  have hmarkov (j : ι) : ν j {x : ℝ | R ≤ |x|} ≤ ENNReal.ofReal δ := by
    have hRpos : 0 < R := hR0.trans_le hR
    have hset : {x : ℝ | R ≤ |x|} = {x : ℝ | ENNReal.ofReal R ≤ ‖x‖ₑ} := by
      ext x
      simp only [Set.mem_ofPred_eq, ← ofReal_norm, Real.norm_eq_abs]
      exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg x)).symm
    rw [hset]
    refine (meas_ge_le_lintegral_div measurable_enorm.aemeasurable
      (by simpa using hRpos) ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right (le_iSup (fun j => ∫⁻ x, ‖x‖ₑ ∂(ν j)) j) _).trans ?_
    apply ENNReal.div_le_of_le_mul
    rw [← ENNReal.ofReal_mul hδ.le]
    refine (le_of_eq (ENNReal.ofReal_toReal hC.ne).symm).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : C.toReal / δ < R := by linarith
    have := (div_lt_iff₀ hδ).mp h1
    nlinarith
  have hmeas : ∀ j : ι, MeasurableSet {x : ℝ | R ≤ |x|} := fun _ =>
    measurableSet_le measurable_const measurable_abs
  have := hB (fun _ => {x : ℝ | R ≤ |x|}) hmeas (iSup_le hmarkov)
  rw [ENNReal.ofReal_toReal htop] at this
  exact (le_iSup (fun j => ∫⁻ x in {x : ℝ | R ≤ |x|}, ‖x‖ₑ ∂(ν j)) i).trans this

/-- (iii) in law space implies (i) in law space, for an arbitrary (possibly
non-measurable) `φ`, with the lower integral. -/
theorem source_law_valleePoussin_implies_tail {ι : Type*} (ν : ι → Measure ℝ)
    (h : SourceLawValleePoussin ν) :
    Tendsto (fun R : ℝ => ⨆ i, ∫⁻ x in {x : ℝ | R ≤ |x|}, ‖x‖ₑ ∂(ν i)) atTop (𝓝 0) := by
  obtain ⟨φ, hratio, hC⟩ := h
  set C := ⨆ i, ∫⁻ x, (φ ‖x‖₊ : ℝ≥0∞) ∂(ν i)
  have hsuper := (quantitative_superlinear_iff_ratio_tendsto φ).mpr hratio
  apply law_tail_tendsto_of_eventually
  intro e he htop
  set ε : ℝ≥0 := e.toNNReal
  have hε : 0 < ε := ENNReal.toNNReal_pos he.ne' htop
  set c : ℝ≥0 := ε / (C.toNNReal + 1)
  have hc : 0 < c := by positivity
  obtain ⟨R1, hR1⟩ := hsuper c hc
  refine ⟨R1, fun R hR i => ?_⟩
  have hS : MeasurableSet {x : ℝ | R ≤ |x|} := measurableSet_le measurable_const measurable_abs
  rw [← lintegral_indicator hS]
  calc ∫⁻ x, {x : ℝ | R ≤ |x|}.indicator (fun x => ‖x‖ₑ) x ∂(ν i)
      ≤ ∫⁻ x, (c : ℝ≥0∞) * (φ ‖x‖₊ : ℝ≥0∞) ∂(ν i) := by
        apply lintegral_mono
        intro x
        by_cases hx : R ≤ |x|
        · rw [Set.indicator_of_mem (show x ∈ {x : ℝ | R ≤ |x|} from hx), enorm_eq_nnnorm]
          change (‖x‖₊ : ℝ≥0∞) ≤ (c : ℝ≥0∞) * (φ ‖x‖₊ : ℝ≥0∞)
          rw [← ENNReal.coe_mul]
          apply ENNReal.coe_le_coe.mpr
          apply hR1
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
          linarith
        · rw [Set.indicator_of_notMem (show x ∉ {x : ℝ | R ≤ |x|} from hx)]
          exact zero_le
    _ = (c : ℝ≥0∞) * ∫⁻ x, (φ ‖x‖₊ : ℝ≥0∞) ∂(ν i) := lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ (c : ℝ≥0∞) * C := by
        gcongr
        exact le_iSup (fun j => ∫⁻ x, (φ ‖x‖₊ : ℝ≥0∞) ∂(ν j)) i
    _ ≤ e := by
        rw [← ENNReal.coe_toNNReal hC.ne, ← ENNReal.coe_toNNReal htop, ← ENNReal.coe_mul]
        apply ENNReal.coe_le_coe.mpr
        change ε / (C.toNNReal + 1) * C.toNNReal ≤ ε
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity : (0 : ℝ≥0) < C.toNNReal + 1)).mpr
        nlinarith

/-- Lines 955–972: for measurable real `X_i` on a probability space with laws
`μ_i`, the source u.i. definition is equivalent to each of the law-space
rewrites (i), (ii) (sets `B_i` depending on `i`) and (iii) (`φ` arbitrary,
not assumed measurable). No integrability of the `X_i` is assumed. -/
theorem source_ui_law_criteria {ι : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    (SourceUIDefinition μ X ↔
      Tendsto (fun R : ℝ => ⨆ i, ∫⁻ x in {x : ℝ | R ≤ |x|}, ‖x‖ₑ ∂(μ.map (X i)))
        atTop (𝓝 0)) ∧
    (SourceUIDefinition μ X ↔ SourceLawEpsDelta (fun i => μ.map (X i))) ∧
    (SourceUIDefinition μ X ↔ SourceLawValleePoussin (fun i => μ.map (X i))) := by
  classical
  have hi := source_ui_law_definition μ X hX
  refine ⟨hi, ⟨fun h => ?_, fun h => hi.mpr (source_law_epsDelta_implies_tail _ h)⟩,
    ⟨fun h => ?_, fun h => hi.mpr (source_law_valleePoussin_implies_tail _ h)⟩⟩
  · obtain ⟨⟨C, hC, hb⟩, hev⟩ := (source_vitali_ui_iff_epsDelta μ X hX).mp h
    refine ⟨?_, fun ε hε => ?_⟩
    · refine lt_of_le_of_lt (iSup_le fun i => ?_) hC
      rw [lintegral_map measurable_enorm (hX i)]
      simpa only [enorm_eq_nnnorm] using hb i
    · obtain ⟨δ', hδ', hs⟩ := hev ε.toNNReal (Real.toNNReal_pos.mpr hε)
      by_cases htop : δ' = ∞
      · refine ⟨1, one_pos, fun B hB _ => iSup_le fun i => ?_⟩
        have := hs (X i ⁻¹' B i) (htop ▸ le_top) i
        rw [← lintegral_indicator (hB i), lintegral_map (measurable_enorm.indicator (hB i)) (hX i)]
        refine le_of_eq_of_le ?_ this
        unfold uiEventMoment
        apply lintegral_congr
        intro ω
        by_cases hω : X i ω ∈ B i <;> simp [Set.indicator, hω, enorm_eq_nnnorm]
      · refine ⟨δ'.toReal, ENNReal.toReal_pos hδ'.ne' htop, fun B hB hsup => iSup_le fun i => ?_⟩
        have hmeas : μ (X i ⁻¹' B i) ≤ δ' := by
          rw [← Measure.map_apply (hX i) (hB i)]
          exact (le_iSup (fun j => μ.map (X j) (B j)) i).trans
            (hsup.trans (by rw [ENNReal.ofReal_toReal htop]))
        have := hs (X i ⁻¹' B i) hmeas i
        rw [← lintegral_indicator (hB i), lintegral_map (measurable_enorm.indicator (hB i)) (hX i)]
        refine le_of_eq_of_le ?_ this
        unfold uiEventMoment
        apply lintegral_congr
        intro ω
        by_cases hω : X i ω ∈ B i <;> simp [Set.indicator, hω, enorm_eq_nnnorm]
  · obtain ⟨φ, hφm, -, -, -, hratio, hb⟩ := (uniformIntegrability_source_criteria μ X hX).2.2
      ((sourceUIDefinition_iff_isUniformlyIntegrable μ X).mp h)
    refine ⟨φ, hratio, lt_of_le_of_lt (iSup_le fun i => ?_) ENNReal.one_lt_top⟩
    show ∫⁻ x, (φ ‖x‖₊ : ℝ≥0∞) ∂(μ.map (X i)) ≤ 1
    rw [lintegral_map (f := fun x : ℝ => (φ ‖x‖₊ : ℝ≥0∞))
      (hφm.comp measurable_nnnorm).coe_nnreal_ennreal (hX i)]
    exact hb i

/-- Companion to (iii): when the family is u.i., the potential in the law-space
criterion can moreover be chosen measurable, monotone, convex, with
`sup_i ∫ φ(|x|) dμ_i ≤ 1`, so the integral is an ordinary Lebesgue integral. -/
theorem source_ui_law_valleePoussin_measurable {ι : Type*} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (h : SourceUIDefinition μ X) :
    ∃ φ : ℝ≥0 → ℝ≥0, Measurable φ ∧ Monotone φ ∧
      UIValleePoussinConstruction.ConvexNNReal φ ∧
      Tendsto (fun x => φ x / x) atTop atTop ∧
      ∀ i, ∫⁻ x, (φ ‖x‖₊ : ℝ≥0∞) ∂(μ.map (X i)) ≤ 1 := by
  obtain ⟨φ, hφm, hmono, hconv, -, hratio, hb⟩ := (uniformIntegrability_source_criteria μ X hX).2.2
    ((sourceUIDefinition_iff_isUniformlyIntegrable μ X).mp h)
  refine ⟨φ, hφm, hmono, hconv, hratio, fun i => ?_⟩
  rw [lintegral_map (f := fun x : ℝ => (φ ‖x‖₊ : ℝ≥0∞))
    (hφm.comp measurable_nnnorm).coe_nnreal_ennreal (hX i)]
  exact hb i

end ProSto.Basics
