import ProSto.Basics.SourceIntegrabilityTails
import ProSto.Basics.UniformIntegrabilitySourceTheorem
import ProSto.Basics.CVduiLpDirect

/-!
# Examples of u.i. families and improved integrability (ch-rappels.tex:822–880)

Example `exui` ("Exemples de familles u.i") with its footnote, and the remark
"Intégrabilité améliorée". Uniform integrability is the source definition (i),
`SourceUIDefinition` (`lim_{R→∞} sup_i E(|X_i| 1_{|X_i| ≥ R}) = 0`, with
expectations of nonnegative variables taken in `[0,∞]`), on the original
probability space. Equivalences with the project's accepted tail and
ε–δ formulations (`sourceUIDefinition_iff_isUniformlyIntegrable`,
`sourceUIDefinition_iff_uniformIntegrable`, `uniformIntegrability_source_criteria`,
`uniformAbsoluteContinuity_iff_source_tails`) are reused.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal

noncomputable section
namespace ProSto.Basics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Eventual-uniform reformulation of the source definition (i). -/
theorem sourceExui_iff_eventually {ι : Type*} (μ : Measure Ω) (X : ι → Ω → ℝ) :
    SourceUIDefinition μ X ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ R in atTop, ∀ i, sourceAbsTail μ (X i) R ≤ ε := by
  unfold SourceUIDefinition
  rw [ENNReal.tendsto_nhds_zero]
  simp only [iSup_le_iff]

theorem sourceExui_absTail_congr_ae (μ : Measure Ω) {X Y : Ω → ℝ} (h : X =ᵐ[μ] Y) (R : ℝ) :
    sourceAbsTail μ X R = sourceAbsTail μ Y R := by
  unfold sourceAbsTail
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  simp [Set.indicator, hω]

/-- `X ∈ L¹` (no measurability beyond the a.e. one carried by `Integrable`)
implies `E(|X| 1_{|X| ≥ R}) → 0`. -/
theorem sourceExui_absTail_tendsto_of_integrable (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) : Tendsto (sourceAbsTail P X) atTop (𝓝 0) := by
  have hm := hX.1.aemeasurable
  have hX' : Integrable (hm.mk X) P := hX.congr hm.ae_eq_mk
  have := (source_integrable_iff_abs_tail_tendsto_zero P (hm.mk X) hm.measurable_mk).1 hX'
  refine this.congr fun R => ?_
  exact (sourceExui_absTail_congr_ae P hm.ae_eq_mk R).symm

/-! ### Item 1: finite subsets of `L¹` -/

/-- ch-rappels.tex:824 "Toute partie finie de `L¹` est u.i.". -/
theorem source_ui_finite_family {ι : Type*} [Finite ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hX : ∀ i, Integrable (X i) P) : SourceUIDefinition P X := by
  rw [sourceExui_iff_eventually]
  intro ε hε
  rw [eventually_all]
  intro i
  exact (ENNReal.tendsto_nhds_zero.1 (sourceExui_absTail_tendsto_of_integrable P (hX i))) ε hε

/-! ### Item 2: integrable domination -/

/-- The pointwise source inequality
`|X_i| 1_{|X_i| ≥ R} ≤ |X| 1_{|X| ≥ R}` when `|X_i| ≤ X`. -/
theorem source_dominated_tail_pointwise {x y R : ℝ} (h : |x| ≤ y) :
    {t : ℝ | R ≤ |t|}.indicator (fun t => ‖t‖ₑ) x ≤
      {t : ℝ | R ≤ |t|}.indicator (fun t => ‖t‖ₑ) y := by
  by_cases hx : R ≤ |x|
  · have hy : R ≤ |y| := hx.trans (h.trans (le_abs_self y))
    rw [Set.indicator_of_mem (by exact hx), Set.indicator_of_mem (by exact hy)]
    rw [eNorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_eq_abs]
    exact h.trans (le_abs_self y)
  · rw [Set.indicator_of_notMem (by exact hx)]; exact bot_le

/-- `E(|X_i| 1_{|X_i| ≥ R}) ≤ E(|X| 1_{|X| ≥ R})` under (a.s.) domination. -/
theorem source_dominated_tail_le (μ : Measure Ω) {Xi Y : Ω → ℝ}
    (h : ∀ᵐ ω ∂μ, |Xi ω| ≤ Y ω) (R : ℝ) : sourceAbsTail μ Xi R ≤ sourceAbsTail μ Y R := by
  unfold sourceAbsTail
  apply lintegral_mono_ae
  filter_upwards [h] with ω hω
  exact source_dominated_tail_pointwise (R := R) hω

/-- ch-rappels.tex:825–832: if `|X_i| ≤ X` for all `i ∈ I` with `X ∈ L¹`, then
`(X_i)_{i∈I}` is u.i. (`I` arbitrary; domination is only required a.s.;
no measurability of the `X_i` is needed). -/
theorem source_ui_of_dominated {ι : Type*} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (Y : Ω → ℝ) (hY : Integrable Y P)
    (hdom : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ Y ω) : SourceUIDefinition P X := by
  rw [sourceExui_iff_eventually]
  intro ε hε
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (sourceExui_absTail_tendsto_of_integrable P hY)) ε hε]
    with R hR i
  exact (source_dominated_tail_le P (hdom i) R).trans hR

/-! ### Item 3: finite unions, convex hull, (non-)stability under span -/

/-- ch-rappels.tex:844: a finite union of u.i. families is u.i.
(union indexed by a finite type `J`, the `j`-th family indexed by `ι j`). -/
theorem source_ui_finite_union {J : Type*} [Finite J] {ι : J → Type*} (μ : Measure Ω)
    (X : ∀ j, ι j → Ω → ℝ) (h : ∀ j, SourceUIDefinition μ (X j)) :
    SourceUIDefinition μ (fun p : (Σ j, ι j) => X p.1 p.2) := by
  simp only [sourceExui_iff_eventually] at h ⊢
  intro ε hε
  filter_upwards [eventually_all.2 fun j => h j ε hε] with R hR p
  exact hR p.1 p.2

/-- Binary union of two u.i. families. -/
theorem source_ui_union {ι κ : Type*} (μ : Measure Ω) (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ)
    (hX : SourceUIDefinition μ X) (hY : SourceUIDefinition μ Y) :
    SourceUIDefinition μ (Sum.elim X Y) := by
  rw [sourceExui_iff_eventually] at hX hY ⊢
  intro ε hε
  filter_upwards [hX ε hε, hY ε hε] with R h1 h2 p
  cases p with
  | inl i => exact h1 i
  | inr k => exact h2 k

theorem sourceExui_convex_measurable :
    Convex ℝ {Y : Ω → ℝ | Measurable Y} := by
  intro f hf g hg a b _ _ _
  exact (hf.const_smul a).add (hg.const_smul b)

theorem sourceExui_convex_eLpNorm_le (μ : Measure Ω) (C : ℝ≥0∞) :
    Convex ℝ {Y : Ω → ℝ | eLpNorm Y 1 μ ≤ C} := by
  intro f hf g hg a b ha hb hab
  simp only [mem_ofPred_eq] at hf hg ⊢
  calc eLpNorm (a • f + b • g) 1 μ ≤ eLpNorm (a • f) 1 μ + eLpNorm (b • g) 1 μ :=
        eLpNorm_add_le le_rfl
    _ = ‖a‖ₑ * eLpNorm f 1 μ + ‖b‖ₑ * eLpNorm g 1 μ := by
        rw [eLpNorm_const_smul, eLpNorm_const_smul]
    _ ≤ ‖a‖ₑ * C + ‖b‖ₑ * C := by gcongr
    _ = C := by
        rw [← add_mul, Real.eNorm_eq_ofReal ha, Real.eNorm_eq_ofReal hb,
          ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]

/-- ch-rappels.tex:844–845: u.i. is stable under taking the convex hull.
Precisely: if `(X_i)_{i∈I}` is a u.i. family of (measurable) random variables,
then the family of all elements of the convex hull of `{X_i : i ∈ I}` (all
finite convex combinations `∑ λ_k X_{i_k}`, `λ_k ≥ 0`, `∑ λ_k = 1`), indexed
by itself, is u.i. -/
theorem source_ui_convexHull {ι : Type*} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (h : SourceUIDefinition P X) :
    SourceUIDefinition P (fun Y : convexHull ℝ (Set.range X) => (Y : Ω → ℝ)) := by
  have hmeasH : ∀ Y : convexHull ℝ (Set.range X), Measurable (Y : Ω → ℝ) := by
    intro Y
    have hsub : convexHull ℝ (Set.range X) ⊆ {Y : Ω → ℝ | Measurable Y} :=
      convexHull_min (by rintro _ ⟨i, rfl⟩; exact hX i) sourceExui_convex_measurable
    exact hsub Y.2
  rw [sourceUIDefinition_iff_uniformIntegrable P X hX] at h
  rw [sourceUIDefinition_iff_uniformIntegrable P _ hmeasH]
  obtain ⟨hu, hC⟩ := h
  refine ⟨?_, ?_⟩
  · rw [unifIntegrable_iff] at hu ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := hu ε hε
    refine ⟨δ, hδ, fun Y s hs => ?_⟩
    have hconv : Convex ℝ {Y : Ω → ℝ | ∀ s, P s ≤ δ → eLpNorm Y 1 (P.restrict s) ≤ ε} := by
      have : {Y : Ω → ℝ | ∀ s, P s ≤ δ → eLpNorm Y 1 (P.restrict s) ≤ ε} =
          ⋂ s ∈ {s : Set Ω | P s ≤ δ}, {Y : Ω → ℝ | eLpNorm Y 1 (P.restrict s) ≤ ε} := by
        ext Y; simp
      rw [this]
      exact convex_iInter₂ fun s _ => sourceExui_convex_eLpNorm_le _ _
    have hsub : convexHull ℝ (Set.range X) ⊆
        {Y : Ω → ℝ | ∀ s, P s ≤ δ → eLpNorm Y 1 (P.restrict s) ≤ ε} :=
      convexHull_min (by rintro _ ⟨i, rfl⟩ s hs; exact hδε i s hs) hconv
    exact hsub Y.2 s hs
  · refine lt_of_le_of_lt (iSup_le fun Y => ?_) hC
    have hsub : convexHull ℝ (Set.range X) ⊆
        {Y : Ω → ℝ | eLpNorm Y 1 P ≤ ⨆ i, eLpNorm (X i) 1 P} :=
      convexHull_min (by rintro _ ⟨i, rfl⟩; exact le_iSup (fun i => eLpNorm (X i) 1 P) i)
        (sourceExui_convex_eLpNorm_le _ _)
    exact hsub Y.2

/-- A random variable which is not a.s. zero exceeds some level `a > 0` with
positive probability. -/
theorem sourceExui_exists_pos_level (μ : Measure Ω) {X : Ω → ℝ} (h : ¬ X =ᵐ[μ] 0) :
    ∃ a : ℝ, 0 < a ∧ μ {ω | a ≤ |X ω|} ≠ 0 := by
  by_contra! hall
  apply h
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {ω | ¬ X ω = (0 : Ω → ℝ) ω} ⊆ ⋃ n : ℕ, {ω | 1 / ((n:ℝ) + 1) ≤ |X ω|} := by
    intro ω hω
    have hpos : 0 < |X ω| := abs_pos.2 hω
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact mem_iUnion.2 ⟨n, hn.le⟩
  exact measure_mono_null hsub (measure_iUnion_null fun n => hall _ (by positivity))

/-- ch-rappels.tex:845–846 ("n'est pas stable par prise d'espace vectoriel
engendré en général"), general form: if a family of measurable variables
contains a member that is not a.s. zero, the family of all elements of the
linear span of its members is never u.i. -/
theorem source_ui_span_not_ui {ι : Type*} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (i₀ : ι) (h₀ : ¬ X i₀ =ᵐ[P] 0) :
    ¬ SourceUIDefinition P (fun Y : Submodule.span ℝ (Set.range X) => (Y : Ω → ℝ)) := by
  intro hui
  obtain ⟨a, ha, hm⟩ := sourceExui_exists_pos_level P h₀
  set m := P {ω | a ≤ |X i₀ ω|} with hmdef
  have hm_top : m ≠ ⊤ := measure_ne_top _ _
  have hm_pos : 0 < m.toReal := ENNReal.toReal_pos hm hm_top
  rw [sourceExui_iff_eventually] at hui
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hui 1 one_pos)
  set R := max R₀ (2 / m.toReal) with hRdef
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set c := R / a
  have hc : 0 < c := div_pos hRpos ha
  have hmem : (c • X i₀) ∈ Submodule.span ℝ (Set.range X) :=
    Submodule.smul_mem _ c (Submodule.subset_span ⟨i₀, rfl⟩)
  have hbound := hR₀ R (le_max_left _ _) ⟨c • X i₀, hmem⟩
  have hS : MeasurableSet {ω | a ≤ |X i₀ ω|} :=
    measurableSet_le measurable_const (hX i₀).abs
  have hlow : {ω | a ≤ |X i₀ ω|}.indicator (fun _ => ENNReal.ofReal R) ≤
      fun ω => {ω | R ≤ |(c • X i₀) ω|}.indicator (fun ω => ‖(c • X i₀) ω‖ₑ) ω := by
    intro ω
    by_cases hω : a ≤ |X i₀ ω|
    · have hge : R ≤ |(c • X i₀) ω| := by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
        calc R = c * a := by simp only [c]; field_simp
          _ ≤ c * |X i₀ ω| := by gcongr
      show _ ≤ {ω | R ≤ |(c • X i₀) ω|}.indicator (fun ω => ‖(c • X i₀) ω‖ₑ) ω
      rw [Set.indicator_of_mem (by exact hω), Set.indicator_of_mem (by exact hge),
        Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hge
    · rw [Set.indicator_of_notMem (by exact hω)]; exact bot_le
  have hineq : ENNReal.ofReal R * m ≤ 1 := by
    calc ENNReal.ofReal R * m = ∫⁻ ω, {ω | a ≤ |X i₀ ω|}.indicator
          (fun _ => ENNReal.ofReal R) ω ∂P := by
          rw [lintegral_indicator_const hS]
      _ ≤ _ := lintegral_mono hlow
      _ ≤ 1 := hbound
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal R * m := by
    rw [← ENNReal.ofReal_toReal hm_top, ← ENNReal.ofReal_mul hRpos.le]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    apply ENNReal.ofReal_le_ofReal
    have : 2 / m.toReal ≤ R := le_max_right _ _
    rwa [div_le_iff₀ hm_pos] at this
  have := h2.trans hineq
  norm_num at this

/-- ch-rappels.tex:844–846, explicit counterexample on any probability space:
the one-member family `{1}` is u.i., but the family of all elements of its
linear span (the constants) is not. -/
theorem source_ui_not_stable_under_span (P : Measure Ω) [IsProbabilityMeasure P] :
    SourceUIDefinition P (fun _ : Unit => (fun _ : Ω => (1 : ℝ))) ∧
      ¬ SourceUIDefinition P (fun Y : Submodule.span ℝ
          (Set.range (fun _ : Unit => (fun _ : Ω => (1 : ℝ)))) => (Y : Ω → ℝ)) := by
  refine ⟨source_ui_finite_family P _ fun _ => integrable_const _, ?_⟩
  apply source_ui_span_not_ui P _ (fun _ => measurable_const) ()
  intro h
  have : ∀ᵐ ω ∂P, False := by
    filter_upwards [h] with ω hω
    simp at hω
  simp at this
  exact IsProbabilityMeasure.ne_zero P this

/-! ### Item 4: `(|X_i|)` u.i. iff `(X_i)` u.i. -/

theorem sourceExui_absTail_abs (μ : Measure Ω) (X : Ω → ℝ) (R : ℝ) :
    sourceAbsTail μ (fun ω => |X ω|) R = sourceAbsTail μ X R := by
  unfold sourceAbsTail
  congr 1; funext ω
  simp [Set.indicator]

/-- ch-rappels.tex:847: `(|X_i|)_{i∈I}` is u.i. iff `(X_i)_{i∈I}` is u.i. -/
theorem source_ui_abs_iff {ι : Type*} (μ : Measure Ω) (X : ι → Ω → ℝ) :
    SourceUIDefinition μ (fun i ω => |X i ω|) ↔ SourceUIDefinition μ X := by
  unfold SourceUIDefinition
  simp only [sourceExui_absTail_abs]

/-! ### Remark "Intégrabilité améliorée": Riemann series -/

/-- ch-rappels.tex:877–879: if `∑_{n≥1} n^{-s} < ∞` for some `s > 0` then
`∑_{n≥1} n^{-s'} < ∞` for some `s' < s` (one may even take `1 < s' < s`),
because the convergence condition `s > 1` is open. -/
theorem source_riemann_series_open {s : ℝ} (_hs : 0 < s)
    (h : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s))) :
    ∃ s' : ℝ, s' < s ∧ 1 < s' ∧ Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s')) := by
  have key : ∀ t : ℝ, Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-t)) ↔ 1 < t := by
    intro t
    have := summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-t)) 1
    simp only [Nat.cast_add, Nat.cast_one] at this
    rw [this, Real.summable_nat_rpow]
    constructor <;> intro h <;> linarith
  have h1 : 1 < s := (key s).1 h
  exact ⟨(1 + s) / 2, by linarith, by linarith, (key _).2 (by linarith)⟩

/-- The convergence set `{s | ∑_{n≥1} n^{-s} < ∞} = (1, ∞)` is open. -/
theorem source_riemann_convergence_set_open :
    {s : ℝ | Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s))} = Ioi 1 ∧
      IsOpen {s : ℝ | Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s))} := by
  have hset : {s : ℝ | Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s))} = Ioi 1 := by
    ext t
    have := summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-t)) 1
    simp only [Nat.cast_add, Nat.cast_one] at this
    simp only [mem_ofPred_eq, mem_Ioi]
    rw [this, Real.summable_nat_rpow]
    constructor <;> intro h <;> linarith
  exact ⟨hset, hset ▸ isOpen_Ioi⟩

/-! ### Item 6: a family bounded in `L¹` need not be u.i. -/

/-- The uniform probability on `[0,1]`, realised on `ℝ`. -/
def sourceUnitIntervalLaw : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- `X_n = (n+1) 1_{(0, 1/(n+1)]}` (the source's `n 1_{(0,1/n]}`, `n ≥ 1`). -/
def sourceL1CounterX (n : ℕ) (ω : ℝ) : ℝ :=
  (Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))).indicator (fun _ => (n : ℝ) + 1) ω

instance sourceUnitIntervalLaw_isProbability : IsProbabilityMeasure sourceUnitIntervalLaw :=
  ⟨by simp [sourceUnitIntervalLaw]⟩

theorem sourceL1CounterX_measurable (n : ℕ) : Measurable (sourceL1CounterX n) :=
  measurable_const.indicator measurableSet_Ioc

theorem sourceL1CounterX_lintegral (n : ℕ) :
    ∫⁻ ω, ‖sourceL1CounterX n ω‖ₑ ∂sourceUnitIntervalLaw = 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hpos]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  unfold sourceL1CounterX
  simp_rw [eNorm_indicator_eq_indicator_eNorm]
  rw [lintegral_indicator_const measurableSet_Ioc, sourceUnitIntervalLaw,
    Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.2 (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hle)),
    Real.volume_Ioc, Real.eNorm_eq_ofReal hpos.le, ← ENNReal.ofReal_mul hpos.le]
  rw [sub_zero, mul_one_div_cancel hpos.ne', ENNReal.ofReal_one]

theorem sourceL1CounterX_tail (n : ℕ) {R : ℝ} (hR : R ≤ (n : ℝ) + 1) :
    sourceAbsTail sourceUnitIntervalLaw (sourceL1CounterX n) R = 1 := by
  rw [← sourceL1CounterX_lintegral n]
  unfold sourceAbsTail
  congr 1; funext ω
  by_cases hω : ω ∈ Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))
  · have hval : sourceL1CounterX n ω = (n : ℝ) + 1 := by
      unfold sourceL1CounterX; rw [Set.indicator_of_mem hω]
    have hmem : R ≤ |sourceL1CounterX n ω| := by
      rw [hval, abs_of_pos (by positivity)]; exact hR
    rw [Set.indicator_of_mem (by exact hmem)]
  · have hval : sourceL1CounterX n ω = 0 := by
      unfold sourceL1CounterX; rw [Set.indicator_of_notMem hω]
    simp [hval, Set.indicator]

/-- ch-rappels.tex:862–863: "une famille bornée dans `L¹` n'est pas forcément
u.i.". Explicit counterexample on `([0,1], Lebesgue)`:
`X_n = (n+1) 1_{(0,1/(n+1)]}` has `E|X_n| = 1` for all `n` but is not u.i. -/
theorem source_L1_bounded_not_ui :
    IsProbabilityMeasure sourceUnitIntervalLaw ∧
      (∀ n, Measurable (sourceL1CounterX n)) ∧
      (∀ n, Integrable (sourceL1CounterX n) sourceUnitIntervalLaw) ∧
      (∀ n, ∫⁻ ω, ‖sourceL1CounterX n ω‖ₑ ∂sourceUnitIntervalLaw = 1) ∧
      ¬ SourceUIDefinition sourceUnitIntervalLaw sourceL1CounterX := by
  refine ⟨inferInstance, sourceL1CounterX_measurable, fun n => ?_,
    sourceL1CounterX_lintegral, ?_⟩
  · refine ⟨(sourceL1CounterX_measurable n).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, sourceL1CounterX_lintegral]; exact ENNReal.one_lt_top
  · rw [sourceExui_iff_eventually]
    intro h
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (h (1 / 2) (by norm_num))
    have hn : R₀ ≤ ((⌈R₀⌉₊ : ℕ) : ℝ) + 1 := by linarith [Nat.le_ceil R₀]
    have := hR₀ R₀ le_rfl ⌈R₀⌉₊
    rw [sourceL1CounterX_tail _ hn] at this
    norm_num at this

/-! ### Footnote: an uncountable supremum need not be measurable -/

theorem sourceExui_exists_not_measurableSet_real : ∃ N : Set ℝ, ¬ MeasurableSet N := by
  by_contra! h
  let s : Set (Set ℝ) := ⋃ a : ℚ, {Iio (a : ℝ)}
  have hb : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom s := by
    rw [BorelSpace.measurable_eq (α := ℝ)]; exact Real.borel_eq_generateFrom_Iio_rat
  have hs : Cardinal.mk s ≤ Cardinal.continuum :=
    ((countable_iUnion fun _ => countable_singleton _).le_aleph0).trans
      Cardinal.aleph0_le_continuum
  have hcard := MeasurableSpace.cardinal_measurableSet_le_continuum hs
  have huniv : {t : Set ℝ | MeasurableSet[MeasurableSpace.generateFrom s] t} = univ :=
    eq_univ_of_forall fun t => hb ▸ h t
  rw [huniv, Cardinal.mk_univ, Cardinal.mk_set, Cardinal.mk_real] at hcard
  exact absurd hcard (not_le.2 (Cardinal.cantor _))

/-- ch-rappels.tex:826–828 (footnote): the domination cannot in general be
written `sup_{i∈I} |X_i| ∈ L¹`, because this pointwise supremum need not be
measurable when `I` is uncountable. Explicit example on `(ℝ, Borel)`: for a
non-Borel `N ⊆ ℝ` (necessarily uncountable), the variables
`X_i = 1_{{i}}`, `i ∈ N`, are measurable, dominated by `1` (hence the family is
u.i. under any probability measure), but `ω ↦ sup_{i∈N} |X_i(ω)| = 1_N(ω)` is
not measurable. -/
theorem source_footnote_uncountable_sup_not_measurable :
    ∃ N : Set ℝ, ¬ N.Countable ∧
      (∀ i : N, Measurable (({(i : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℝ)))) ∧
      (∀ i : N, ∀ ω, |({(i : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℝ)) ω| ≤ 1) ∧
      (∀ P : Measure ℝ, IsProbabilityMeasure P →
        SourceUIDefinition P (fun i : N => ({(i : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℝ)))) ∧
      (∀ ω, (⨆ i : N, |({(i : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℝ)) ω|) =
        N.indicator (fun _ => (1 : ℝ)) ω) ∧
      ¬ Measurable (fun ω => ⨆ i : N, |({(i : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℝ)) ω|) := by
  obtain ⟨N, hN⟩ := sourceExui_exists_not_measurableSet_real
  have hNne : N.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; exact hN MeasurableSet.empty
  have : Nonempty N := hNne.to_subtype
  have hbound : ∀ i : N, ∀ ω, |({(i : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
    intro i ω
    by_cases h : ω ∈ ({(i : ℝ)} : Set ℝ) <;> simp [Set.indicator, h]
  have hsup : ∀ ω, (⨆ i : N, |({(i : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℝ)) ω|) =
      N.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ N
    · rw [Set.indicator_of_mem hω]
      apply le_antisymm (ciSup_le fun i => hbound i ω)
      have hbdd : BddAbove (Set.range fun i : N =>
          |({(i : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℝ)) ω|) :=
        ⟨1, by rintro _ ⟨i, rfl⟩; exact hbound i ω⟩
      refine le_ciSup_of_le hbdd ⟨ω, hω⟩ ?_
      simp
    · rw [Set.indicator_of_notMem hω]
      have : ∀ i : N, |({(i : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℝ)) ω| = 0 := by
        intro i
        have hne : ω ∉ ({(i : ℝ)} : Set ℝ) := by
          intro h; rw [mem_singleton_iff] at h; exact hω (h ▸ i.2)
        simp [Set.indicator_of_notMem hne]
      simp only [this, ciSup_const]
  refine ⟨N, fun hc => hN hc.measurableSet,
    fun i => measurable_const.indicator (measurableSet_singleton _), hbound,
    fun P _ => source_ui_of_dominated P _ (fun _ => 1) (integrable_const _)
      (fun i => ae_of_all _ (hbound i)), hsup, ?_⟩
  intro hm
  have : Measurable (N.indicator (fun _ => (1 : ℝ))) := by
    have heq : (fun ω => ⨆ i : N, |({(i : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℝ)) ω|) =
        N.indicator (fun _ => (1 : ℝ)) := funext hsup
    rwa [heq] at hm
  exact hN ((measurable_indicator_const_iff (1 : ℝ)).1 this)

/-! ### Remark "Intégrabilité améliorée": `X ∈ L¹ ⇒ φ(|X|) ∈ L¹` for some `φ ∈ Φ` -/

/-- ch-rappels.tex:871–873: the de la Vallée Poussin criterion for the u.i.
singleton `{X}` shows that `X ∈ L¹` implies `φ(|X|) ∈ L¹` for some `φ ∈ Φ`
(`φ : ℝ₊ → ℝ₊` nondecreasing with `φ(x)/x → +∞`). The potential produced is
moreover measurable, convex and `φ(x) ≤ x²`, and `E φ(|X|) ≤ 1`. -/
theorem source_improved_integrability (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Integrable X P) :
    ∃ φ : ℝ≥0 → ℝ≥0, Monotone φ ∧ Tendsto (fun x => φ x / x) atTop atTop ∧
      Measurable φ ∧ UIValleePoussinConstruction.ConvexNNReal φ ∧ (∀ x, φ x ≤ x * x) ∧
      Integrable (fun ω => (φ ‖X ω‖₊ : ℝ)) P ∧ ∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂P ≤ 1 := by
  have hm := hX.1.aemeasurable
  set Y := hm.mk X
  have hYm : Measurable Y := hm.measurable_mk
  have hXY : X =ᵐ[P] Y := hm.ae_eq_mk
  have hY : Integrable Y P := hX.congr hXY
  have hsing : SourceUIDefinition P (fun _ : Unit => Y) :=
    (sourceUIDefinition_singleton_iff_integrable P Y hYm).2 hY
  rw [sourceUIDefinition_iff_isUniformlyIntegrable] at hsing
  obtain ⟨φ, hφm, hmono, hconv, hsq, hratio, hint⟩ :=
    (uniformIntegrability_source_criteria P (fun _ : Unit => Y) (fun _ => hYm)).2.2 hsing
  have hint' : ∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂P ≤ 1 := by
    calc ∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂P = ∫⁻ ω, (φ ‖Y ω‖₊ : ℝ≥0∞) ∂P :=
          lintegral_congr_ae (hXY.mono fun ω hω => by simp only [hω])
      _ ≤ 1 := hint ()
  refine ⟨φ, hmono, hratio, hφm, hconv, hsq, ?_, hint'⟩
  have hmeas : Measurable (fun ω => (φ ‖Y ω‖₊ : ℝ)) :=
    measurable_coe_nnreal_real.comp (hφm.comp (measurable_nnNorm.comp hYm))
  refine ⟨hmeas.aestronglyMeasurable.congr
    (hXY.mono fun ω hω => by simp only [hω]), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc ∫⁻ ω, ‖(φ ‖X ω‖₊ : ℝ)‖ₑ ∂P = ∫⁻ ω, (φ ‖X ω‖₊ : ℝ≥0∞) ∂P := by
        congr 1; funext ω; simp [Real.eNorm_eq_ofReal]
    _ < ⊤ := lt_of_le_of_lt hint' ENNReal.one_lt_top

/-! ### Item 5bis: bounded in `L^p`, `p > 1` ⇒ u.i. -/

theorem sourceExui_rpow_superlinear {p : ℝ} (hp : 1 < p) :
    Tendsto (fun x : ℝ≥0 => x ^ p / x) atTop atTop := by
  apply (quantitative_superlinear_iff_ratio_tendsto _).1
  intro c hc
  have ht := tendsto_rpow_atTop (show 0 < p - 1 by linarith)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (ht.eventually_ge_atTop (1 / (c : ℝ)))
  refine ⟨(max R₀ 1).toNNReal, fun x hx => ?_⟩
  have hx' : max R₀ 1 ≤ (x : ℝ) := by
    have := (Real.toNNReal_le_iff_le_coe).1 hx; exact this
  have hx1 : (1 : ℝ) ≤ x := (le_max_right _ _).trans hx'
  have hxpos : (0 : ℝ) < x := by linarith
  have hpow := hR₀ x ((le_max_left _ _).trans hx')
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow]
  have hsplit : (x : ℝ) ^ p = (x : ℝ) ^ (p - 1) * x := by
    conv_lhs => rw [show p = (p - 1) + 1 by ring]
    rw [Real.rpow_add hxpos, Real.rpow_one]
  rw [hsplit]
  have hcpos : (0 : ℝ) < c := hc
  have : 1 ≤ (c : ℝ) * (x : ℝ) ^ (p - 1) := by
    rw [div_le_iff₀ hcpos] at hpow; linarith
  nlinarith

/-- ch-rappels.tex:859–860: a family bounded in `L^p` for a real `p > 1`
(`sup_i E|X_i|^p < ∞`) is u.i., via the de la Vallée Poussin criterion with
`φ(x) = x^p`. -/
theorem source_ui_of_bounded_Lp {ι : Type*} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) {p : ℝ} (hp : 1 < p)
    (hbdd : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ i, ∫⁻ ω, ‖X i ω‖ₑ ^ p ∂P ≤ C) :
    SourceUIDefinition P X := by
  rw [sourceUIDefinition_iff_isUniformlyIntegrable]
  obtain ⟨C, hC, hbd⟩ := hbdd
  apply source_potential_implies_tails (fun i => measurable_nnNorm.comp (hX i))
  refine ⟨fun x => x ^ p, (NNReal.continuous_rpow_const (by linarith)).measurable,
    sourceExui_rpow_superlinear hp, C, hC, fun i => ?_⟩
  refine le_trans (le_of_eq ?_) (hbd i)
  congr 1; funext ω
  rw [ENNReal.coe_rpow_of_nonneg _ (by linarith), eNorm_eq_nnNorm]
  rfl

/-! ### Item 5: `L^p` convergence -/

theorem sourceExui_nnnorm_abs_rpow (x p : ℝ) : ‖|x| ^ p‖₊ = ‖x‖₊ ^ p := by
  ext
  rw [coe_nnNorm, NNReal.coe_rpow, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]

theorem sourceExui_abs_rpow_iff {ι : Type*} (μ : Measure Ω) (Y : ι → Ω → ℝ) (p : ℝ) :
    SourceUIDefinition μ (fun i ω => |Y i ω| ^ p) ↔
      IsUniformlyIntegrable μ (fun i ω => ‖Y i ω‖₊ ^ p) := by
  rw [sourceUIDefinition_iff_isUniformlyIntegrable]
  simp only [sourceExui_nnnorm_abs_rpow]

/-- ch-rappels.tex:848–858: for `p ≥ 1`, if `X ∈ L^p`, `X_n ∈ L^p` and
`X_n → X` in `L^p` (`E|X_n − X|^p → 0`), then the families
`(|X_n|^p)_{n} ∪ {|X|^p}` (indexed by `Option ℕ`: `none ↦ |X|^p`,
`some n ↦ |X_n|^p`) and `(|X_n − X|^p)_{n}` are u.i. -/
theorem source_ui_of_Lp_convergence (P : Measure Ω) [IsProbabilityMeasure P]
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ) (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    {p : ℝ} (hp : 1 ≤ p)
    (hXp : ∫⁻ ω, ‖X ω‖ₑ ^ p ∂P < ∞) (hXnp : ∀ n, ∫⁻ ω, ‖Xn n ω‖ₑ ^ p ∂P < ∞)
    (hconv : Tendsto (fun n => ∫⁻ ω, ‖Xn n ω - X ω‖ₑ ^ p ∂P) atTop (𝓝 0)) :
    SourceUIDefinition P
        (fun o : Option ℕ => o.elim (fun ω => |X ω| ^ p) (fun n ω => |Xn n ω| ^ p)) ∧
      SourceUIDefinition P (fun n ω => |Xn n ω - X ω| ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  have hpowm : ∀ {f : Ω → ℝ}, Measurable f → Measurable (fun ω => ‖f ω‖₊ ^ p) :=
    fun hf => (NNReal.continuous_rpow_const hp0).measurable.comp (measurable_nnNorm.comp hf)
  have henorm : ∀ x : ℝ, ((‖x‖₊ ^ p : ℝ≥0) : ℝ≥0∞) = ‖x‖ₑ ^ p := fun x => by
    rw [ENNReal.coe_rpow_of_nonneg _ hp0, eNorm_eq_nnNorm]
  -- finiteness of the error moments
  have hErrfin : ∀ n, ∫⁻ ω, ‖Xn n ω - X ω‖ₑ ^ p ∂P < ∞ := by
    intro n
    have hpt : ∀ ω, ‖Xn n ω - X ω‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p * (‖Xn n ω‖ₑ ^ p + ‖X ω‖ₑ ^ p) :=
      fun ω => by simpa only [eNorm_eq_nnNorm] using CVduiLp.abs_sub_rpow_le (x := Xn n ω) (y := X ω) hp0
    calc ∫⁻ ω, ‖Xn n ω - X ω‖ₑ ^ p ∂P ≤ ∫⁻ ω, (2 : ℝ≥0∞) ^ p * (‖Xn n ω‖ₑ ^ p + ‖X ω‖ₑ ^ p) ∂P :=
          lintegral_mono hpt
      _ = (2 : ℝ≥0∞) ^ p * (∫⁻ ω, ‖Xn n ω‖ₑ ^ p ∂P + ∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 (by norm_num)),
            lintegral_add_left ((hXn n).eNorm.pow_const p)]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0 (by norm_num))
          (ENNReal.add_lt_top.2 ⟨hXnp n, hXp⟩)
  -- errors
  have hErrUI : IsUniformlyIntegrable P (fun n ω => ‖Xn n ω - X ω‖₊ ^ p) := by
    have hZm : ∀ n, Measurable (fun ω => ‖Xn n ω - X ω‖₊ ^ p) :=
      fun n => hpowm ((hXn n).sub hX)
    apply (uniformAbsoluteContinuity_iff_source_tails P _ hZm).1
    apply CVduiLpErrorSequenceUI.hasUniformAbsoluteContinuity_of_lintegral_tendsto_zero _ hZm
    · intro n; simp only [henorm]; exact hErrfin n
    · simp only [henorm]; exact hconv
  -- powers of X_n
  have hPowUI : IsUniformlyIntegrable P (fun n ω => ‖Xn n ω‖₊ ^ p) := by
    apply (uniformAbsoluteContinuity_iff_source_tails P _ (fun n => hpowm (hXn n))).1
    refine (CVduiLpDirect.probability_and_uniformIntegrability_of_error_moment_tendsto_zero
      Xn hXn hp X hX ?_ ?_ ?_).2
    · simpa only [eNorm_eq_nnNorm] using hXp
    · intro n; simpa only [eNorm_eq_nnNorm] using hErrfin n
    · simpa only [eNorm_eq_nnNorm] using hconv
  -- the single variable |X|^p
  have hXint : Integrable (fun ω => |X ω| ^ p) P := by
    refine ⟨(hX.abs.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    calc ∫⁻ ω, ‖|X ω| ^ p‖ₑ ∂P = ∫⁻ ω, ‖X ω‖ₑ ^ p ∂P := by
          congr 1; funext ω; rw [eNorm_eq_nnNorm, sourceExui_nnnorm_abs_rpow, henorm]
      _ < ⊤ := hXp
  have hXtail := sourceExui_absTail_tendsto_of_integrable P hXint
  refine ⟨?_, (sourceExui_abs_rpow_iff P _ p).2 hErrUI⟩
  have hPow := (sourceExui_abs_rpow_iff P Xn p).2 hPowUI
  rw [sourceExui_iff_eventually] at hPow ⊢
  intro ε hε
  filter_upwards [hPow ε hε, (ENNReal.tendsto_nhds_zero.1 hXtail) ε hε] with R h1 h2 o
  cases o with
  | none => exact h2
  | some n => exact h1 n

end ProSto.Basics
