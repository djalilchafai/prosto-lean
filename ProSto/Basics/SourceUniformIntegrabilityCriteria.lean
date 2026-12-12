import ProSto.Basics.UniformIntegrabilitySourceTheorem
import ProSto.Basics.SourceIntegrabilityTails

/-!
# Theorem `ui` of ch-rappels.tex (lines 670–793), in source notation

Original probability space `P`, an arbitrary index type `I` (possibly empty),
a family `X : I → Ω → ℝ`. All expectations of nonnegative variables
(`E|X_i|`, `E(|X_i| 1_A)`, `E(|X_i| 1_{|X_i| ≥ R})`, `E φ(|X_i|)`) are lower
integrals with values in `[0,∞]`, and `sup_{i∈I}` is the supremum in `[0,∞]`
(equal to `0` when `I = ∅`); no Bochner junk value is ever used.

* (i)  `SourceUIDefinition` (accepted, `SourceIntegrabilityTails.lean`);
* (ii) `SourceUIEpsDelta`: `sup_i E|X_i| < ∞` and
  `∀ ε>0 ∃ δ>0 ∀ A ∈ 𝒜, P(A) ≤ δ → sup_i E(|X_i| 1_A) ≤ ε`;
* (iii) `SourceUIValleePoussin`: a measurable `φ : ℝ₊ → ℝ₊` with
  `φ(x)/x → +∞` and `sup_i E φ(|X_i|) < ∞` (no monotonicity required).

The proof follows the course: (i)⇒(ii) by the splits at `R` and the choice
`δ = ε/R_ε`; (ii)⇒(i) by Markov and the double supremum over `i, j`;
(iii)⇒(i) by `|x| ≤ ε φ(|x|)` for `|x| ≥ R_ε`; (i)⇒(iii) by the hinge sum
`φ(x) = Σ_m (x - x_m)₊` built on thresholds with tails `≤ 2^{-m}`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
noncomputable section
namespace ProSto.Basics

open UIValleePoussinConstruction

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- `E(|X| 1_A)`, as an element of `[0,∞]`. -/
def sourceAbsEvent (P : Measure Ω) (X : Ω → ℝ) (A : Set Ω) : ℝ≥0∞ :=
  ∫⁻ ω, A.indicator (fun ω => ‖X ω‖ₑ) ω ∂P

/-- Criterion (ii) of theorem `ui` (epsilon–delta criterion with
boundedness in `L¹`), events `A ∈ 𝒜` and real `ε, δ > 0`. -/
def SourceUIEpsDelta (P : Measure Ω) (X : I → Ω → ℝ) : Prop :=
  (⨆ i, ∫⁻ ω, ‖X i ω‖ₑ ∂P) < ∞ ∧
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set Ω, MeasurableSet A →
    P A ≤ ENNReal.ofReal δ → (⨆ i, sourceAbsEvent P (X i) A) ≤ ENNReal.ofReal ε

/-- Criterion (iii) of theorem `ui` (de la Vallée Poussin): a measurable
`φ : ℝ₊ → ℝ₊` with `φ(x)/x → +∞` and `sup_i E φ(|X_i|) < ∞`. -/
def SourceUIValleePoussin (P : Measure Ω) (X : I → Ω → ℝ) : Prop :=
  ∃ φ : ℝ≥0 → ℝ≥0, Measurable φ ∧ Tendsto (fun x => φ x / x) atTop atTop ∧
    (⨆ i, ∫⁻ ω, (φ ‖X i ω‖₊ : ℝ≥0∞) ∂P) < ∞

/-- The class `Φ` (line 697): increasing `φ : ℝ₊ → ℝ₊` with `φ(x)/x → +∞`. -/
def SourcePhiClass (φ : ℝ≥0 → ℝ≥0) : Prop :=
  Monotone φ ∧ Tendsto (fun x => φ x / x) atTop atTop

/-! ### General facts on tails -/

theorem sourceAbsTail_antitone (P : Measure Ω) (X : Ω → ℝ) : Antitone (sourceAbsTail P X) := by
  intro R S hRS
  unfold sourceAbsTail
  apply lintegral_mono
  intro ω
  exact Set.indicator_le_indicator_of_subset
    (s := {ω | S ≤ |X ω|}) (t := {ω | R ≤ |X ω|})
    (fun ω (h : S ≤ |X ω|) => (show R ≤ |X ω| from hRS.trans h)) (fun _ => bot_le) ω

/-- Unfolding of the limit in (i): for every `ε > 0` and every lower bound
`R₀`, some `R ≥ R₀` has `sup_i E(|X_i| 1_{|X_i| ≥ R}) ≤ ε`. -/
theorem sourceUIDefinition_iff_eps (P : Measure Ω) (X : I → Ω → ℝ) :
    SourceUIDefinition P X ↔ ∀ ε : ℝ, 0 < ε → ∀ R₀ : ℝ, ∃ R, R₀ ≤ R ∧
      (⨆ i, sourceAbsTail P (X i) R) ≤ ENNReal.ofReal ε := by
  unfold SourceUIDefinition
  rw [ENNReal.tendsto_nhds_zero]
  constructor
  · intro h ε hε R₀
    obtain ⟨R, hR⟩ := ((h _ (ENNReal.ofReal_pos.2 hε)).and (eventually_ge_atTop R₀)).exists
    exact ⟨R, hR.2, hR.1⟩
  · intro h e he
    by_cases htop : e = ⊤
    · exact Eventually.of_forall fun _ => htop ▸ le_top
    obtain ⟨R, -, hR⟩ := h e.toReal (ENNReal.toReal_pos he.ne' htop) 0
    rw [ENNReal.ofReal_toReal htop] at hR
    filter_upwards [eventually_ge_atTop R] with S hS
    exact iSup_le fun i => (sourceAbsTail_antitone P (X i) hS).trans
      ((le_iSup (fun i => sourceAbsTail P (X i) R) i).trans hR)

/-! ### Proof of (i) ⇒ (ii) (lines 709–728) -/

/-- Line 711–714: `E|X_i| = E(|X_i| 1_{|X_i|<R}) + E(|X_i| 1_{|X_i|≥R})
≤ R + sup_j E(|X_j| 1_{|X_j|≥R})`. No measurability is needed. -/
theorem source_ui_moment_le_add_tail (P : Measure Ω) [IsProbabilityMeasure P]
    (X : I → Ω → ℝ) (R : ℝ) (i : I) :
    ∫⁻ ω, ‖X i ω‖ₑ ∂P ≤ ENNReal.ofReal R + ⨆ j, sourceAbsTail P (X j) R := by
  have hpt : ∀ ω, ‖X i ω‖ₑ ≤ ENNReal.ofReal R +
      {ω | R ≤ |X i ω|}.indicator (fun ω => ‖X i ω‖ₑ) ω := by
    intro ω
    by_cases hω : R ≤ |X i ω|
    · rw [Set.indicator_of_mem (by exact hω)]; exact le_add_self
    · rw [Set.indicator_of_notMem (by exact hω), add_zero, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_of_not_ge hω)
  calc ∫⁻ ω, ‖X i ω‖ₑ ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal R + {ω | R ≤ |X i ω|}.indicator (fun ω => ‖X i ω‖ₑ) ω) ∂P :=
        lintegral_mono hpt
    _ = ENNReal.ofReal R + sourceAbsTail P (X i) R := by
        rw [lintegral_add_left measurable_const]; simp [sourceAbsTail]
    _ ≤ ENNReal.ofReal R + ⨆ j, sourceAbsTail P (X j) R := by
        gcongr; exact le_iSup (fun j => sourceAbsTail P (X j) R) i

/-- (i) implies boundedness in `L¹`. -/
theorem source_ui_bounded_of_definition (P : Measure Ω) [IsProbabilityMeasure P]
    (X : I → Ω → ℝ) (h : SourceUIDefinition P X) : (⨆ i, ∫⁻ ω, ‖X i ω‖ₑ ∂P) < ∞ := by
  obtain ⟨R, -, hR⟩ := (sourceUIDefinition_iff_eps P X).1 h 1 one_pos 0
  refine lt_of_le_of_lt (iSup_le fun i => source_ui_moment_le_add_tail P X R i) ?_
  exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hR.trans_lt ENNReal.ofReal_lt_top⟩

/-- Line 722–726: `E(|X| 1_A) = E(|X| 1_{|X|<R} 1_A) + E(|X| 1_{|X|≥R} 1_A)
≤ R P(A) + E(|X| 1_{|X|≥R})` for every event `A ∈ 𝒜`. -/
theorem source_ui_event_le (P : Measure Ω) (X : Ω → ℝ) {A : Set Ω} (hA : MeasurableSet A)
    (R : ℝ) : sourceAbsEvent P X A ≤ ENNReal.ofReal R * P A + sourceAbsTail P X R := by
  have hpt : ∀ ω, A.indicator (fun ω => ‖X ω‖ₑ) ω ≤
      A.indicator (fun _ => ENNReal.ofReal R) ω +
        {ω | R ≤ |X ω|}.indicator (fun ω => ‖X ω‖ₑ) ω := by
    intro ω
    by_cases hA' : ω ∈ A
    · rw [Set.indicator_of_mem hA', Set.indicator_of_mem hA']
      by_cases hω : R ≤ |X ω|
      · rw [Set.indicator_of_mem (by exact hω)]; exact le_add_self
      · rw [Set.indicator_of_notMem (by exact hω), add_zero, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_of_not_ge hω)
    · rw [Set.indicator_of_notMem hA']; exact bot_le
  calc sourceAbsEvent P X A
      ≤ ∫⁻ ω, (A.indicator (fun _ => ENNReal.ofReal R) ω +
          {ω | R ≤ |X ω|}.indicator (fun ω => ‖X ω‖ₑ) ω) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal R * P A + sourceAbsTail P X R := by
        rw [lintegral_add_left (measurable_const.indicator hA), lintegral_indicator_const hA]
        rfl

/-- Lines 717–727: if `R_ε > 0` and `sup_i E(|X_i| 1_{|X_i|≥R_ε}) ≤ ε`, then
every `A ∈ 𝒜` with `P(A) ≤ δ_ε = ε/R_ε` has `sup_i E(|X_i| 1_A) ≤ 2ε`. -/
theorem source_ui_event_small (P : Measure Ω) (X : I → Ω → ℝ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hRε : (⨆ i, sourceAbsTail P (X i) R) ≤ ENNReal.ofReal ε) {A : Set Ω}
    (hA : MeasurableSet A) (hPA : P A ≤ ENNReal.ofReal (ε / R)) :
    (⨆ i, sourceAbsEvent P (X i) A) ≤ ENNReal.ofReal (2 * ε) := by
  refine iSup_le fun i => (source_ui_event_le P (X i) hA R).trans ?_
  calc ENNReal.ofReal R * P A + sourceAbsTail P (X i) R
      ≤ ENNReal.ofReal R * ENNReal.ofReal (ε / R) + ENNReal.ofReal ε := by
        gcongr
        exact (le_iSup (fun i => sourceAbsTail P (X i) R) i).trans hRε
    _ = ENNReal.ofReal (2 * ε) := by
        rw [← ENNReal.ofReal_mul hR.le, mul_div_cancel₀ ε hR.ne', two_mul,
          ENNReal.ofReal_add hε.le hε.le]

/-- (i) ⇒ (ii), following lines 709–728. No measurability is needed. -/
theorem source_ui_definition_implies_epsDelta (P : Measure Ω) [IsProbabilityMeasure P]
    (X : I → Ω → ℝ) (h : SourceUIDefinition P X) : SourceUIEpsDelta P X := by
  refine ⟨source_ui_bounded_of_definition P X h, fun ε hε => ?_⟩
  obtain ⟨R, hR1, hR⟩ := (sourceUIDefinition_iff_eps P X).1 h (ε / 2) (by positivity) 1
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  refine ⟨ε / 2 / R, by positivity, fun A hA hPA => ?_⟩
  have := source_ui_event_small P X (by positivity) hR0 hR hA hPA
  rwa [show 2 * (ε / 2) = ε by ring] at this

/-! ### Proof of (ii) ⇒ (i) (lines 729–737) -/

/-- Markov's inequality, line 732: `P(|X_j| ≥ R) ≤ R⁻¹ sup_i E|X_i|`. -/
theorem source_ui_markov (P : Measure Ω) (X : I → Ω → ℝ) (hX : ∀ i, AEMeasurable (X i) P)
    (j : I) {R : ℝ} (hR : 0 < R) :
    P {ω | R ≤ |X j ω|} ≤ (⨆ i, ∫⁻ ω, ‖X i ω‖ₑ ∂P) / ENNReal.ofReal R := by
  have hset : {ω | R ≤ |X j ω|} = {ω | ENNReal.ofReal R ≤ ‖X j ω‖ₑ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).symm
  rw [hset]
  exact (meas_ge_le_lintegral_div (hX j).eNorm (ENNReal.ofReal_pos.2 hR).ne'
    ENNReal.ofReal_ne_top).trans
    (ENNReal.div_le_div_right (le_iSup (fun i => ∫⁻ ω, ‖X i ω‖ₑ ∂P) j) _)

/-- Lines 729–737: under (ii), `lim_{R→∞} sup_{i,j} E(|X_i| 1_{|X_j| ≥ R}) = 0`.
Measurability up to null sets suffices (the tail events are replaced by
measurable hulls of the same probability). -/
theorem source_ui_epsDelta_double_sup_tendsto (P : Measure Ω) (X : I → Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) P) (h : SourceUIEpsDelta P X) :
    Tendsto (fun R : ℝ => ⨆ i, ⨆ j,
      ∫⁻ ω, {ω | R ≤ |X j ω|}.indicator (fun ω => ‖X i ω‖ₑ) ω ∂P) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  by_cases htop : e = ⊤
  · exact Eventually.of_forall fun _ => htop ▸ le_top
  obtain ⟨δ, hδ, hA⟩ := h.2 e.toReal (ENNReal.toReal_pos he.ne' htop)
  rw [ENNReal.ofReal_toReal htop] at hA
  set M := ⨆ i, ∫⁻ ω, ‖X i ω‖ₑ ∂P
  have hM : M ≠ ⊤ := h.1.ne
  have hlim : Tendsto (fun R : ℝ => M / ENNReal.ofReal R) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => (ENNReal.ofReal R)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_iff.2 ENNReal.tendsto_ofReal_atTop
    simpa [div_eq_mul_inv] using ENNReal.Tendsto.const_mul h1 (Or.inr hM)
  filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ)),
    eventually_gt_atTop 0] with R hR hR0
  refine iSup_le fun i => iSup_le fun j => ?_
  set B := {ω | R ≤ |X j ω|}
  have hPB : P (toMeasurable P B) ≤ ENNReal.ofReal δ := by
    rw [measure_toMeasurable]; exact (source_ui_markov P X hX j hR0).trans hR.le
  have hsmall := hA _ (measurableSet_toMeasurable P B) hPB
  refine le_trans ?_ ((le_iSup (fun i => sourceAbsEvent P (X i) (toMeasurable P B)) i).trans hsmall)
  exact lintegral_mono fun ω => Set.indicator_le_indicator_of_subset
    (subset_toMeasurable P B) (fun _ => bot_le) ω

/-- (ii) ⇒ (i), lines 729–737 (take `i = j` in the double supremum). -/
theorem source_ui_epsDelta_implies_definition (P : Measure Ω) (X : I → Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) P) (h : SourceUIEpsDelta P X) : SourceUIDefinition P X := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (source_ui_epsDelta_double_sup_tendsto P X hX h) (fun _ => bot_le) ?_
  intro R
  exact iSup_mono fun i => le_iSup (fun j =>
    ∫⁻ ω, {ω | R ≤ |X j ω|}.indicator (fun ω => ‖X i ω‖ₑ) ω ∂P) i

/-! ### Proof of (iii) ⇒ (i) (lines 738–746) -/

/-- Lines 738–746: if `φ(x)/x → ∞` then for every `ε > 0` there is `R_ε ≥ 0`
with `|x| ≤ ε φ(|x|)` for `|x| ≥ R_ε`, hence
`sup_i E(|X_i| 1_{|X_i|≥R_ε}) ≤ ε sup_i E(φ(|X_i|) 1_{|X_i|≥R_ε})
≤ ε sup_i E φ(|X_i|)`. Neither monotonicity nor measurability is used. -/
theorem source_ui_potential_tail_bound (P : Measure Ω) (X : I → Ω → ℝ)
    (φ : ℝ≥0 → ℝ≥0) (hφ : Tendsto (fun x => φ x / x) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ x : ℝ, R ≤ |x| → |x| ≤ ε * φ ‖x‖₊) ∧
      (⨆ i, sourceAbsTail P (X i) R) ≤ ENNReal.ofReal ε *
        ⨆ i, ∫⁻ ω, {ω | R ≤ |X i ω|}.indicator (fun ω => (φ ‖X i ω‖₊ : ℝ≥0∞)) ω ∂P ∧
      ENNReal.ofReal ε *
          (⨆ i, ∫⁻ ω, {ω | R ≤ |X i ω|}.indicator (fun ω => (φ ‖X i ω‖₊ : ℝ≥0∞)) ω ∂P) ≤
        ENNReal.ofReal ε * ⨆ i, ∫⁻ ω, (φ ‖X i ω‖₊ : ℝ≥0∞) ∂P := by
  obtain ⟨R₀, hR₀⟩ := (quantitative_superlinear_iff_ratio_tendsto φ).2 hφ ε.toNNReal
    (Real.toNNReal_pos.2 hε)
  have hpt : ∀ x : ℝ, (R₀ : ℝ) ≤ |x| → ‖x‖₊ ≤ ε.toNNReal * φ ‖x‖₊ := fun x hx =>
    hR₀ _ (by rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact hx)
  refine ⟨R₀, R₀.2, fun x hx => ?_, ?_, ?_⟩
  · have := NNReal.coe_le_coe.2 (hpt x hx)
    rwa [NNReal.coe_mul, Real.coe_toNNReal _ hε.le, coe_nnNorm, Real.norm_eq_abs] at this
  · refine iSup_le fun i => ?_
    calc sourceAbsTail P (X i) R₀
        ≤ ∫⁻ ω, ENNReal.ofReal ε *
            {ω | (R₀ : ℝ) ≤ |X i ω|}.indicator (fun ω => (φ ‖X i ω‖₊ : ℝ≥0∞)) ω ∂P := by
          unfold sourceAbsTail
          refine lintegral_mono fun ω => ?_
          by_cases hω : (R₀ : ℝ) ≤ |X i ω|
          · rw [Set.indicator_of_mem (by exact hω), Set.indicator_of_mem (by exact hω),
              eNorm_eq_nnNorm]
            have := ENNReal.coe_le_coe.2 (hpt _ hω)
            rwa [ENNReal.coe_mul] at this
          · rw [Set.indicator_of_notMem (by exact hω)]; exact bot_le
      _ = ENNReal.ofReal ε *
            ∫⁻ ω, {ω | (R₀ : ℝ) ≤ |X i ω|}.indicator (fun ω => (φ ‖X i ω‖₊ : ℝ≥0∞)) ω ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr; exact le_iSup (fun i => ∫⁻ ω, {ω | (R₀ : ℝ) ≤ |X i ω|}.indicator
            (fun ω => (φ ‖X i ω‖₊ : ℝ≥0∞)) ω ∂P) i
  · gcongr with i ω
    exact Set.indicator_le_self _ _ ω

/-- (iii) ⇒ (i), lines 738–746. -/
theorem source_ui_valleePoussin_implies_definition (P : Measure Ω) (X : I → Ω → ℝ)
    (h : SourceUIValleePoussin P X) : SourceUIDefinition P X := by
  obtain ⟨φ, -, hφ, hS⟩ := h
  set S := ⨆ i, ∫⁻ ω, (φ ‖X i ω‖₊ : ℝ≥0∞) ∂P
  rw [sourceUIDefinition_iff_eps]
  intro ε hε R₁
  have hs : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  obtain ⟨R, -, -, hR, hR'⟩ := source_ui_potential_tail_bound P X φ hφ
    (ε := ε / (S.toReal + 1)) (by positivity)
  refine ⟨max R R₁, le_max_right _ _, ?_⟩
  calc (⨆ i, sourceAbsTail P (X i) (max R R₁))
      ≤ ⨆ i, sourceAbsTail P (X i) R :=
        iSup_mono fun i => sourceAbsTail_antitone P (X i) (le_max_left _ _)
    _ ≤ ENNReal.ofReal (ε / (S.toReal + 1)) * S := hR.trans hR'
    _ = ENNReal.ofReal (ε / (S.toReal + 1) * S.toReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hS.ne]
    _ ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

/-! ### Lines 701–706: superlinear potentials bound the first moments -/

/-- If `φ(x)/x → ∞` there is `R` with `E|Y| ≤ R + E φ(|Y|)` for every real
variable `Y` (`|y| ≤ R` or `|y| ≤ φ(|y|)` pointwise). -/
theorem source_moment_le_add_potential (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : ℝ≥0 → ℝ≥0) (hφ : Tendsto (fun x => φ x / x) atTop atTop) :
    ∃ R : ℝ≥0, ∀ Y : Ω → ℝ, ∫⁻ ω, ‖Y ω‖ₑ ∂P ≤ R + ∫⁻ ω, (φ ‖Y ω‖₊ : ℝ≥0∞) ∂P := by
  obtain ⟨R, hR⟩ := (quantitative_superlinear_iff_ratio_tendsto φ).2 hφ 1 one_pos
  refine ⟨R, fun Y => ?_⟩
  have hpt : ∀ ω, ‖Y ω‖ₑ ≤ (R : ℝ≥0∞) + (φ ‖Y ω‖₊ : ℝ≥0∞) := by
    intro ω
    rw [eNorm_eq_nnNorm, ← ENNReal.coe_add, ENNReal.coe_le_coe]
    by_cases h : R ≤ ‖Y ω‖₊
    · exact (one_mul (φ _) ▸ hR _ h).trans le_add_self
    · exact (le_of_not_ge h).trans le_self_add
  calc ∫⁻ ω, ‖Y ω‖ₑ ∂P ≤ ∫⁻ ω, ((R : ℝ≥0∞) + (φ ‖Y ω‖₊ : ℝ≥0∞)) ∂P := lintegral_mono hpt
    _ = R + ∫⁻ ω, (φ ‖Y ω‖₊ : ℝ≥0∞) ∂P := by
        rw [lintegral_add_left measurable_const]; simp

/-- Lines 705–706 (sharpened: monotonicity and measurability of `φ` are not
needed): `sup_i E φ(|X_i|) < ∞` with `φ(x)/x → ∞` implies `sup_i E|X_i| < ∞`. -/
theorem source_bounded_of_superlinear_potential (P : Measure Ω) [IsProbabilityMeasure P]
    (X : I → Ω → ℝ) (φ : ℝ≥0 → ℝ≥0) (hφ : Tendsto (fun x => φ x / x) atTop atTop)
    (h : (⨆ i, ∫⁻ ω, (φ ‖X i ω‖₊ : ℝ≥0∞) ∂P) < ∞) : (⨆ i, ∫⁻ ω, ‖X i ω‖ₑ ∂P) < ∞ := by
  obtain ⟨R, hR⟩ := source_moment_le_add_potential P φ hφ
  refine lt_of_le_of_lt (b := (R : ℝ≥0∞) + ⨆ i, ∫⁻ ω, (φ ‖X i ω‖₊ : ℝ≥0∞) ∂P)
    (iSup_le fun i => (hR (X i)).trans ?_) (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, h⟩)
  gcongr
  exact le_iSup (fun i => ∫⁻ ω, (φ ‖X i ω‖₊ : ℝ≥0∞) ∂P) i

/-- Lines 705–706, literal form: for `φ ∈ Φ`. -/
theorem source_bounded_of_phiClass (P : Measure Ω) [IsProbabilityMeasure P]
    (X : I → Ω → ℝ) (φ : ℝ≥0 → ℝ≥0) (hφ : SourcePhiClass φ)
    (h : (⨆ i, ∫⁻ ω, (φ ‖X i ω‖₊ : ℝ≥0∞) ∂P) < ∞) : (⨆ i, ∫⁻ ω, ‖X i ω‖ₑ ∂P) < ∞ :=
  source_bounded_of_superlinear_potential P X φ hφ.2 h

/-! ### Proof of (i) ⇒ (iii) (lines 747–778) -/

/-- Lines 765–767: thresholds `x_m ↗ +∞` (indexed here by `n = m - 1`), with
`x_m ≥ m` and `sup_i E(|X_i| 1_{|X_i| ≥ x_m}) ≤ 2^{-m}`. No measurability. -/
theorem source_ui_thresholds (P : Measure Ω) (X : I → Ω → ℝ) (h : SourceUIDefinition P X) :
    ∃ x : ℕ → ℝ≥0, Monotone x ∧ (∀ n : ℕ, (n + 1 : ℝ≥0) ≤ x n) ∧
      Tendsto x atTop atTop ∧
      ∀ n i, sourceAbsTail P (X i) (x n) ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
  have hUI := (sourceUIDefinition_iff_isUniformlyIntegrable P X).1 h
  let τ := threshold P (fun i ω => ‖X i ω‖₊) hUI
  have hτ : ∀ n : ℕ, (n + 1 : ℝ≥0) ≤ τ n := threshold_ge_index P _ hUI
  refine ⟨τ, threshold_mono P _ hUI, hτ, ?_, fun n i => ?_⟩
  · exact tendsto_atTop_mono (fun n => le_self_add.trans (hτ n)) tendsto_natCast_atTop_atTop
  · have h1 := sourceAbsTail_le_uiTail P (X i) (τ n) (τ n) le_rfl
    have h2 : tailIntegral P (fun ω => ‖X i ω‖₊) (τ n) ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
      threshold_tail hUI n i
    exact h1.trans h2

/-- Convexity of the hinge-sum potential, as an honest convex function on
`ℝ₊ = [0,∞)`: bridge from the NNReal two-point convexity. -/
theorem convexOn_Ici_of_convexNNReal {φ : ℝ≥0 → ℝ≥0} (h : ConvexNNReal φ) :
    ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => (φ x.toNNReal : ℝ)) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_Ici] at hx hy
  have ha1 : a.toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one]; linarith
  have hb' : (1 - a.toNNReal) = b.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_sub ha1, Real.coe_toNNReal _ hb, NNReal.coe_one, Real.coe_toNNReal _ ha]
    linarith
  have harg : (a • x + b • y).toNNReal =
      a.toNNReal * x.toNNReal + (1 - a.toNNReal) * y.toNNReal := by
    apply NNReal.eq
    rw [hb', Real.coe_toNNReal _ (by simp only [smul_eq_mul]; positivity)]
    simp only [smul_eq_mul, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ ha,
      Real.coe_toNNReal _ hb, Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hy]
  have key := NNReal.coe_le_coe.2 (h a.toNNReal x.toNNReal y.toNNReal ha1)
  rw [← harg, hb'] at key
  simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ ha,
    Real.coe_toNNReal _ hb] at key
  simpa only [smul_eq_mul] using key

/-- `φ(0) = 0` for the hinge-sum potential. -/
theorem sourcePotentialNN_zero (τ : ℕ → ℝ≥0) : sourcePotentialNN τ 0 = 0 := by
  simp [sourcePotentialNN, reLUTerm]

/-! The hinge sum `φ(x) = Σ_m (x - x_m)₊` for an ARBITRARY threshold sequence
`x_m → +∞` (no `x_m ≥ m`, no monotonicity needed); the course's `x_m ↗ +∞`
is a special case. -/

/-- Finitely many hinge terms are nonzero at each `x`, since `x_m → ∞`. -/
theorem source_hingeSum_summable (τ : ℕ → ℝ≥0) (hτ : Tendsto τ atTop atTop) (x : ℝ≥0) :
    Summable (fun n => reLUTerm x (τ n)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hτ.eventually_ge_atTop x)
  refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn => ?_
  have : N ≤ n := by simpa using hn
  exact tsub_eq_zero_of_le (hN n this)

theorem source_reLUTerm_convex (a t x y : ℝ≥0) (ht : t ≤ 1) :
    reLUTerm (t * x + (1 - t) * y) a ≤ t * reLUTerm x a + (1 - t) * reLUTerm y a := by
  unfold reLUTerm
  rw [tsub_le_iff_right]
  calc t * x + (1 - t) * y ≤ t * (x - a + a) + (1 - t) * (y - a + a) := by
        gcongr <;> exact le_tsub_add
    _ = t * (x - a) + (1 - t) * (y - a) + (t + (1 - t)) * a := by ring
    _ = t * (x - a) + (1 - t) * (y - a) + a := by rw [add_tsub_cancel_of_le ht, one_mul]

theorem source_hingeSum_convexNNReal (τ : ℕ → ℝ≥0) (hτ : Tendsto τ atTop atTop) :
    ConvexNNReal (sourcePotentialNN τ) := by
  intro t x y ht
  have hs := source_hingeSum_summable τ hτ
  have hright : Summable (fun n => t * reLUTerm x (τ n) + (1 - t) * reLUTerm y (τ n)) :=
    ((hs x).mul_left t).add ((hs y).mul_left (1 - t))
  calc sourcePotentialNN τ (t * x + (1 - t) * y)
      ≤ ∑' n, (t * reLUTerm x (τ n) + (1 - t) * reLUTerm y (τ n)) :=
        Summable.tsum_le_tsum (fun n => source_reLUTerm_convex (τ n) t x y ht) (hs _) hright
    _ = t * sourcePotentialNN τ x + (1 - t) * sourcePotentialNN τ y := by
        rw [Summable.tsum_add ((hs x).mul_left t) ((hs y).mul_left (1 - t)),
          tsum_mul_left, tsum_mul_left]; rfl

/-- Lines 755–762: for any thresholds `x_m → +∞`, the hinge sum
`φ(x) = Σ_m (x - x_m)₊` is finite, increasing, convex on `ℝ₊`. -/
theorem source_hingeSum_increasing_convex (τ : ℕ → ℝ≥0) (hτ : Tendsto τ atTop atTop) :
    (∀ x, Summable (fun n => reLUTerm x (τ n))) ∧ Monotone (sourcePotentialNN τ) ∧
      ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => (sourcePotentialNN τ x.toNNReal : ℝ)) := by
  refine ⟨source_hingeSum_summable τ hτ, fun x y hxy => ?_,
    convexOn_Ici_of_convexNNReal (source_hingeSum_convexNNReal τ hτ)⟩
  exact Summable.tsum_le_tsum (fun n => tsub_le_tsub_right hxy _)
    (source_hingeSum_summable τ hτ x) (source_hingeSum_summable τ hτ y)

theorem source_hinge_div_eq (x a : ℝ≥0) (hx : 0 < x) : reLUTerm x a / x = 1 - a / x := by
  unfold reLUTerm
  by_cases ha : a ≤ x
  · apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_sub ha, NNReal.coe_sub ((div_le_one hx).2 ha),
      NNReal.coe_div, NNReal.coe_one]
    have : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
    field_simp
  · have h1 : x - a = 0 := tsub_eq_zero_of_le (le_of_not_ge ha)
    have h2 : 1 ≤ a / x := (le_div_iff₀ hx).2 (by rw [one_mul]; exact (le_of_not_ge ha))
    rw [h1, zero_div, tsub_eq_zero_of_le h2]

/-- Lines 763–764, for any thresholds `x_m → +∞`: `φ(x)/x = Σ_m (1 - x_m/x)₊`
(NNReal truncated subtraction is the positive part), nondecreasing in `x > 0`,
and tending to `+∞`. -/
theorem source_hingeSum_ratio (τ : ℕ → ℝ≥0) (hτ : Tendsto τ atTop atTop) :
    (∀ x : ℝ≥0, 0 < x → sourcePotentialNN τ x / x = ∑' n, (1 - τ n / x)) ∧
      (∀ x y : ℝ≥0, 0 < x → x ≤ y → sourcePotentialNN τ x / x ≤ sourcePotentialNN τ y / y) ∧
      Tendsto (fun x => sourcePotentialNN τ x / x) atTop atTop := by
  have hs := source_hingeSum_summable τ hτ
  have hid : ∀ x : ℝ≥0, 0 < x → sourcePotentialNN τ x / x = ∑' n, (1 - τ n / x) := by
    intro x hx
    rw [sourcePotentialNN, div_eq_mul_inv, ← tsum_mul_right]
    exact tsum_congr fun n => by rw [← div_eq_mul_inv, source_hinge_div_eq x _ hx]
  refine ⟨hid, fun x y hx hxy => ?_, ?_⟩
  · have hy : 0 < y := hx.trans_le hxy
    have ht : x / y ≤ 1 := (div_le_one hy).2 hxy
    have hconv := source_hingeSum_convexNNReal τ hτ (x / y) y 0 ht
    rw [mul_zero, add_zero, div_mul_cancel₀ x hy.ne', sourcePotentialNN_zero, mul_zero,
      add_zero] at hconv
    rw [div_le_div_iff₀ hx hy]
    calc sourcePotentialNN τ x * y ≤ x / y * sourcePotentialNN τ y * y := by gcongr
      _ = sourcePotentialNN τ y * x := by
          rw [mul_comm (x / y), mul_assoc, div_mul_cancel₀ x hy.ne']
  · rw [tendsto_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge (2 * b)
    let T : ℝ≥0 := ∑ n ∈ Finset.range N, τ n
    filter_upwards [eventually_ge_atTop (2 * T + 1)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    have hsr : Summable (fun n => 1 - τ n / x) :=
      ((hs x).mul_right x⁻¹).congr fun n => by rw [← div_eq_mul_inv, source_hinge_div_eq x _ hx0]
    rw [hid x hx0]
    have hterm : ∀ n ∈ Finset.range N, (2⁻¹ : ℝ≥0) ≤ 1 - τ n / x := by
      intro n hn
      have hτT : τ n ≤ T := Finset.single_le_sum (fun i _ => zero_le) hn
      have hdiv : τ n / x ≤ 2⁻¹ := by
        rw [div_le_iff₀ hx0]
        have : 2 * τ n ≤ x := le_trans (by gcongr) (le_trans le_self_add hx)
        calc τ n = 2⁻¹ * (2 * τ n) := by rw [← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
          _ ≤ 2⁻¹ * x := by gcongr
      apply le_tsub_of_add_le_left
      calc τ n / x + 2⁻¹ ≤ 2⁻¹ + 2⁻¹ := by gcongr
        _ = 1 := by rw [← two_mul, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ≥0) ≠ 0)]
    calc b = 2⁻¹ * (2 * b) := by rw [← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
      _ ≤ 2⁻¹ * N := by gcongr
      _ = ∑ n ∈ Finset.range N, (2⁻¹ : ℝ≥0) := by simp [mul_comm]
      _ ≤ ∑ n ∈ Finset.range N, (1 - τ n / x) := Finset.sum_le_sum hterm
      _ ≤ ∑' n, (1 - τ n / x) := hsr.sum_le_tsum _ (fun _ _ => zero_le)

/-- Lines 774–777: with `x_m ≥ m` at most `⌊x⌋` terms are nonzero, each
`≤ x`, whence `φ(x) ≤ x²`. -/
theorem source_hingeSum_le_sq (τ : ℕ → ℝ≥0) (hτ : ∀ n : ℕ, (n + 1 : ℝ≥0) ≤ τ n) :
    (∀ x : ℝ≥0, ∀ n ∉ Finset.range ⌊x⌋₊, reLUTerm x (τ n) = 0) ∧
      ∀ x : ℝ≥0, sourcePotentialNN τ x ≤ x ^ 2 :=
  ⟨fun x _ hn => reLUTerm_eq_zero_after_floor τ hτ x hn,
    fun x => (sourcePotentialNN_le_sq τ hτ x).trans_eq (sq x).symm⟩

/-- Lines 768–772, first inequality, for any thresholds `x_m → +∞`:
`E φ(|X|) ≤ Σ_m E(|X| 1_{|X| ≥ x_m})`. -/
theorem source_hingeSum_moment_le_sum_tails (P : Measure Ω) (X : Ω → ℝ) (hX : AEMeasurable X P)
    (τ : ℕ → ℝ≥0) (hτ : Tendsto τ atTop atTop) :
    ∫⁻ ω, (sourcePotentialNN τ ‖X ω‖₊ : ℝ≥0∞) ∂P ≤ ∑' n, sourceAbsTail P X (τ n) := by
  have heq : ∀ ω, (sourcePotentialNN τ ‖X ω‖₊ : ℝ≥0∞) =
      ∑' n, (reLUTerm ‖X ω‖₊ (τ n) : ℝ≥0∞) := fun ω =>
    ENNReal.coe_tsum (source_hingeSum_summable τ hτ _)
  simp_rw [heq]
  have hmeas : ∀ n, AEMeasurable (fun ω => (reLUTerm ‖X ω‖₊ (τ n) : ℝ≥0∞)) P := fun n =>
    ((measurable_id.sub measurable_const).comp_aemeasurable hX.nnNorm).coe_nnreal_ennreal
  rw [lintegral_tsum hmeas]
  refine tsum_le_tsum fun n => lintegral_mono fun ω => ?_
  by_cases hω : ((τ n : ℝ≥0) : ℝ) ≤ |X ω|
  · rw [Set.indicator_of_mem (by exact hω), eNorm_eq_nnNorm]
    exact ENNReal.coe_le_coe.2 tsub_le_self
  · have : ‖X ω‖₊ ≤ τ n := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact (le_of_not_ge hω)
    simp [reLUTerm, tsub_eq_zero_of_le this]

/-- Lines 768–773: for any thresholds `x_m → +∞` whose tails are bounded by a
summable sequence `a_m` uniformly in `i`, `sup_i E φ(|X_i|) ≤ Σ a_m`; with
`a_m = 2^{-m}` this gives `≤ 1`. -/
theorem source_hingeSum_sup_moment_le (P : Measure Ω) (X : I → Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) P) (τ : ℕ → ℝ≥0) (hτ : Tendsto τ atTop atTop)
    (a : ℕ → ℝ≥0∞) (ha : ∀ n i, sourceAbsTail P (X i) (τ n) ≤ a n) :
    (⨆ i, ∫⁻ ω, (sourcePotentialNN τ ‖X i ω‖₊ : ℝ≥0∞) ∂P) ≤ ∑' n, a n :=
  iSup_le fun i => (source_hingeSum_moment_le_sum_tails P (X i) (hX i) τ hτ).trans
    (tsum_le_tsum fun n => ha n i)

theorem source_geometric_sum : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1)) = 1 := by
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- (i) ⇒ (iii) together with the addendum (lines 693–694): `φ` can be taken
measurable, increasing, convex on `ℝ₊`, with `φ(x) ≤ x²`, `φ(x)/x → ∞` and
`sup_i E φ(|X_i|) ≤ 1`. It is the course's hinge sum on the thresholds of
`source_ui_thresholds`. -/
theorem source_ui_definition_implies_potential (P : Measure Ω) (X : I → Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) P) (h : SourceUIDefinition P X) :
    ∃ φ : ℝ≥0 → ℝ≥0, Measurable φ ∧ Monotone φ ∧
      ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => (φ x.toNNReal : ℝ)) ∧ (∀ x, φ x ≤ x ^ 2) ∧
      Tendsto (fun x => φ x / x) atTop atTop ∧
      (⨆ i, ∫⁻ ω, (φ ‖X i ω‖₊ : ℝ≥0∞) ∂P) ≤ 1 := by
  obtain ⟨τ, -, hτ, hτlim, htail⟩ := source_ui_thresholds P X h
  obtain ⟨-, hmono, hconv⟩ := source_hingeSum_increasing_convex τ hτlim
  refine ⟨sourcePotentialNN τ, sourcePotentialNN_measurable τ, hmono, hconv,
    (source_hingeSum_le_sq τ hτ).2, (source_hingeSum_ratio τ hτlim).2.2, ?_⟩
  exact (source_hingeSum_sup_moment_le P X hX τ hτlim _ htail).trans_eq source_geometric_sum

/-! ### Theorem `ui` (lines 670–695) -/

/-- Theorem `ui`: for a family `(X_i)_{i∈I}` of real random variables
(measurable up to null sets; in particular any family in `L¹`), (i) ⇔ (ii),
(i) ⇔ (iii), and in that case (iii) holds with `φ` increasing, convex,
`φ(x) ≤ x²`. -/
theorem source_ui_criteria (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) P) :
    (SourceUIDefinition P X ↔ SourceUIEpsDelta P X) ∧
    (SourceUIDefinition P X ↔ SourceUIValleePoussin P X) ∧
    (SourceUIDefinition P X → ∃ φ : ℝ≥0 → ℝ≥0, Measurable φ ∧ Monotone φ ∧
      ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => (φ x.toNNReal : ℝ)) ∧ (∀ x, φ x ≤ x ^ 2) ∧
      Tendsto (fun x => φ x / x) atTop atTop ∧
      (⨆ i, ∫⁻ ω, (φ ‖X i ω‖₊ : ℝ≥0∞) ∂P) ≤ 1) := by
  refine ⟨⟨source_ui_definition_implies_epsDelta P X, source_ui_epsDelta_implies_definition P X hX⟩,
    ⟨fun h => ?_, source_ui_valleePoussin_implies_definition P X⟩,
    source_ui_definition_implies_potential P X hX⟩
  obtain ⟨φ, hm, -, -, -, hφ, h1⟩ := source_ui_definition_implies_potential P X hX h
  exact ⟨φ, hm, hφ, h1.trans_lt ENNReal.one_lt_top⟩

/-- Theorem `ui` as a list of equivalent properties. -/
theorem source_ui_tfae (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) P) :
    List.TFAE [SourceUIDefinition P X, SourceUIEpsDelta P X, SourceUIValleePoussin P X] := by
  obtain ⟨h12, h13, -⟩ := source_ui_criteria P X hX
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_finish

/-- Theorem `ui` with the literal standing hypothesis `(X_i)_{i∈I} ⊂ L¹`. -/
theorem source_ui_criteria_L1 (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → ℝ)
    (hX : ∀ i, Integrable (X i) P) :
    (SourceUIDefinition P X ↔ SourceUIEpsDelta P X) ∧
    (SourceUIDefinition P X ↔ SourceUIValleePoussin P X) ∧
    (SourceUIDefinition P X → ∃ φ : ℝ≥0 → ℝ≥0, Measurable φ ∧ Monotone φ ∧
      ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => (φ x.toNNReal : ℝ)) ∧ (∀ x, φ x ≤ x ^ 2) ∧
      Tendsto (fun x => φ x / x) atTop atTop ∧
      (⨆ i, ∫⁻ ω, (φ ‖X i ω‖₊ : ℝ≥0∞) ∂P) ≤ 1) :=
  source_ui_criteria P X fun i => (hX i).aemeasurable

end ProSto.Basics
