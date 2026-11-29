import ProSto.Basics.TightnessValleePoussin
import ProSto.Basics.SourceIntegrabilityTails
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Tightness of one probability and the theorem `tension`

Source: `ch-rappels.tex`, lines 989–1067.

* lines 989–1003: a probability on `ℝ` satisfies `μ([-R,R]) → 1`,
  `μ([-R,R]ᶜ) → 0`, hence is tight; the same holds for every probability on a
  Hausdorff, locally compact, σ-compact space with its Borel σ-algebra (local
  compactness is not used); the first-moment analogue
  `E(|X| 1_{|X| ≥ R}) → 0` for `X ∈ L¹` is the accepted
  `source_integrable_iff_abs_tail_tendsto_zero`.
* lines 1005–1017: theorem `tension`, with real `ε > 0`, real levels `r ≥ 0`
  and suprema over the family, reduced to the accepted equivalence
  `isTightFamily_iff_hasCompactSublevelPotential`.
* lines 1019–1022: the random-variable reformulation.
* lines 1034–1067: the steps of the source proof (finite-level sublevel
  convention, unboundedness / constant potential, Markov estimate, the
  increasing finite unions `K'_n = ⋃_{k=1}^n K_{ε_k}` and the potential
  `φ = ∑_{n ≥ 1} 1_{K'_nᶜ}`).
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace ProSto.Basics

/-! ## Lines 989–1003 -/

/-- Lines 989–992: for a probability on `ℝ`, `μ([-R,R]) → μ(ℝ) = 1` and
`μ([-R,R]ᶜ) → 0` as `R → ∞`. -/
theorem source_real_probability_interval_tendsto (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun R : ℝ => μ (Icc (-R) R)) atTop (𝓝 1) ∧
      Tendsto (fun R : ℝ => μ (Icc (-R) R)ᶜ) atTop (𝓝 0) := by
  have hmono : Monotone (fun R : ℝ => Icc (-R) R) := fun a b hab =>
    Icc_subset_Icc (neg_le_neg hab) hab
  have hU : (⋃ R : ℝ, Icc (-R) R) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨|x|, ?_⟩
    exact ⟨neg_abs_le x, le_abs_self x⟩
  have h1 : Tendsto (fun R : ℝ => μ (Icc (-R) R)) atTop (𝓝 1) := by
    have := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rwa [hU, measure_univ] at this
  refine ⟨h1, ?_⟩
  have h2 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h1
    (Or.inl ENNReal.one_ne_top)
  simp only [tsub_self] at h2
  refine h2.congr fun R => ?_
  rw [prob_compl_eq_one_sub measurableSet_Icc]

/-- Lines 992–994: every probability on `ℝ` is tight. -/
theorem source_real_probability_tight (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set ℝ, IsCompact K ∧ μ Kᶜ ≤ ENNReal.ofReal ε := by
  intro ε hε
  have h := (source_real_probability_interval_tendsto μ).2
  obtain ⟨R, hR⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  exact ⟨Icc (-R) R, isCompact_Icc, hR.le⟩

/-- Lines 994–996 (sharper): every probability on a σ-compact Hausdorff space
with its Borel σ-algebra is tight. -/
theorem source_probability_tight_of_sigmaCompact {E : Type*} [TopologicalSpace E]
    [T2Space E] [SigmaCompactSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ μ Kᶜ ≤ ENNReal.ofReal ε := by
  intro ε hε
  have h1 : Tendsto (fun n => μ (compactCovering E n)) atTop (𝓝 1) := by
    have := tendsto_measure_iUnion_atTop (μ := μ) (fun _ _ h => compactCovering_subset E h)
    rwa [iUnion_compactCovering, measure_univ] at this
  have h2 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h1
    (Or.inl ENNReal.one_ne_top)
  simp only [tsub_self] at h2
  obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨compactCovering E n, isCompact_compactCovering E n, ?_⟩
  rw [prob_compl_eq_one_sub (isCompact_compactCovering E n).isClosed.measurableSet]
  exact hn.le

/-- Lines 994–996, with the source hypotheses: separated, locally compact,
countable at infinity, Borel σ-algebra. -/
theorem source_probability_tight_of_locallyCompact_sigmaCompact {E : Type*}
    [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] [SigmaCompactSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ μ Kᶜ ≤ ENNReal.ofReal ε :=
  source_probability_tight_of_sigmaCompact μ

/-- Lines 996–998: the first-moment analogue, `E(|X| 1_{|X| ≥ R}) → 0` for
`X ∈ L¹` (reuse of the accepted characterization). -/
theorem source_integrable_abs_tail_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    (hi : Integrable X P) : Tendsto (sourceAbsTail P X) atTop (𝓝 0) :=
  (source_integrable_iff_abs_tail_tendsto_zero P X hX).1 hi

/-! ## Theorem `tension` (lines 1005–1017) -/

section Tension

variable {ι E : Type*} [MeasurableSpace E] [TopologicalSpace E]

omit [MeasurableSpace E] in
/-- Line 1034: the sublevel sets are `{φ ≤ r}`, `r ≥ 0` real; this is the
same as the finite extended levels used by `HasCompactSublevelPotential`. -/
theorem source_sublevel_convention (φ : E → ℝ≥0∞) :
    (∀ r : ℝ≥0∞, r ≠ ∞ → IsCompact {x | φ x ≤ r}) ↔
      (∀ r : ℝ, 0 ≤ r → IsCompact {x | φ x ≤ ENNReal.ofReal r}) := by
  constructor
  · intro h r _
    exact h _ ENNReal.ofReal_ne_top
  · intro h r hr
    have := h r.toReal ENNReal.toReal_nonneg
    rwa [ENNReal.ofReal_toReal hr] at this

/-- Property (i) of the theorem `tension`, literally. -/
def SourceTensionI (μ : ι → Measure E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ (⨆ i, μ i Kᶜ) ≤ ENNReal.ofReal ε

/-- Property (ii) of the theorem `tension`, literally. -/
def SourceTensionII (μ : ι → Measure E) : Prop :=
  ∃ φ : E → ℝ≥0∞, Measurable φ ∧
    (∀ r : ℝ, 0 ≤ r → IsCompact {x | φ x ≤ ENNReal.ofReal r}) ∧
    (⨆ i, ∫⁻ x, φ x ∂μ i) < ∞

theorem sourceTensionI_iff_isTightFamily (μ : ι → Measure E) :
    SourceTensionI μ ↔ IsTightFamily μ := by
  constructor
  · intro h ε h0 htop
    obtain ⟨K, hK, hKμ⟩ := h ε.toReal (ENNReal.toReal_pos h0 htop)
    rw [ENNReal.ofReal_toReal htop] at hKμ
    exact ⟨K, hK, fun i => (le_iSup (fun i => μ i Kᶜ) i).trans hKμ⟩
  · intro h ε hε
    obtain ⟨K, hK, hKμ⟩ := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε).ne'
      ENNReal.ofReal_ne_top
    exact ⟨K, hK, iSup_le hKμ⟩

theorem sourceTensionII_iff_hasCompactSublevelPotential (μ : ι → Measure E) :
    SourceTensionII μ ↔ HasCompactSublevelPotential μ := by
  constructor
  · rintro ⟨φ, hφ, hsub, hC⟩
    exact ⟨φ, hφ, (source_sublevel_convention φ).2 hsub, _, hC.ne,
      fun i => le_iSup (fun i => ∫⁻ x, φ x ∂μ i) i⟩
  · rintro ⟨φ, hφ, hsub, C, hC, hle⟩
    exact ⟨φ, hφ, (source_sublevel_convention φ).1 hsub,
      lt_of_le_of_lt (iSup_le hle) hC.lt_top⟩

variable [BorelSpace E] [T2Space E]

/-- **Theorem `tension`** (lines 1005–1017), for families of probability
measures on a Hausdorff space with its Borel σ-algebra (the probability
assumption is not needed and is dropped). -/
theorem source_tension (μ : ι → Measure E) : SourceTensionI μ ↔ SourceTensionII μ := by
  rw [sourceTensionI_iff_isTightFamily, sourceTensionII_iff_hasCompactSublevelPotential]
  exact isTightFamily_iff_hasCompactSublevelPotential μ

/-- Lines 1019–1022: with random variables `X_i ∼ μ_i` (each on its own
probability space), (i) reads `sup_i P(X_i ∉ K_ε) ≤ ε` and (ii) reads
`sup_i E(φ(X_i)) < ∞`; both are equivalent to the measure versions. -/
theorem source_tension_random_variables {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → E) (hX : ∀ i, Measurable (X i))
    (μ : ι → Measure E) (hlaw : ∀ i, (P i).map (X i) = μ i) :
    (SourceTensionI μ ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
        (⨆ i, P i {ω | X i ω ∉ K}) ≤ ENNReal.ofReal ε) ∧
    (SourceTensionII μ ↔
      ∃ φ : E → ℝ≥0∞, Measurable φ ∧
        (∀ r : ℝ, 0 ≤ r → IsCompact {x | φ x ≤ ENNReal.ofReal r}) ∧
        (⨆ i, ∫⁻ ω, φ (X i ω) ∂P i) < ∞) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
        (⨆ i, P i {ω | X i ω ∉ K}) ≤ ENNReal.ofReal ε) ↔
      ∃ φ : E → ℝ≥0∞, Measurable φ ∧
        (∀ r : ℝ, 0 ≤ r → IsCompact {x | φ x ≤ ENNReal.ofReal r}) ∧
        (⨆ i, ∫⁻ ω, φ (X i ω) ∂P i) < ∞) := by
  have hK (K : Set E) (hK : IsCompact K) (i : ι) : μ i Kᶜ = P i {ω | X i ω ∉ K} := by
    rw [← hlaw i, Measure.map_apply (hX i) hK.isClosed.measurableSet.compl]
    rfl
  have hI (φ : E → ℝ≥0∞) (hφ : Measurable φ) (i : ι) :
      ∫⁻ x, φ x ∂μ i = ∫⁻ ω, φ (X i ω) ∂P i := by
    rw [← hlaw i, lintegral_map hφ (hX i)]
  have h1 : SourceTensionI μ ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
        (⨆ i, P i {ω | X i ω ∉ K}) ≤ ENNReal.ofReal ε := by
    refine forall₂_congr fun ε _ => exists_congr fun K => ?_
    constructor
    · rintro ⟨hc, h⟩
      exact ⟨hc, by simpa only [hK K hc] using h⟩
    · rintro ⟨hc, h⟩
      exact ⟨hc, by simpa only [hK K hc] using h⟩
  have h2 : SourceTensionII μ ↔
      ∃ φ : E → ℝ≥0∞, Measurable φ ∧
        (∀ r : ℝ, 0 ≤ r → IsCompact {x | φ x ≤ ENNReal.ofReal r}) ∧
        (⨆ i, ∫⁻ ω, φ (X i ω) ∂P i) < ∞ := by
    refine exists_congr fun φ => ?_
    constructor
    · rintro ⟨hφ, hs, h⟩
      exact ⟨hφ, hs, by simpa only [hI φ hφ] using h⟩
    · rintro ⟨hφ, hs, h⟩
      exact ⟨hφ, hs, by simpa only [hI φ hφ] using h⟩
  exact ⟨h1, h2, h1.symm.trans ((source_tension μ).trans h2)⟩

end Tension

/-! ## The proof of `tension` (lines 1034–1067) -/

section Proof

variable {ι E : Type*} [MeasurableSpace E] [TopologicalSpace E]

omit [MeasurableSpace E] in
/-- Lines 1035–1036: on a noncompact space, a potential with compact finite
sublevel sets has no sublevel set equal to `E` and is unbounded. -/
theorem source_potential_unbounded_of_noncompact (hE : ¬ CompactSpace E)
    (φ : E → ℝ≥0∞) (hsub : ∀ r : ℝ, 0 ≤ r → IsCompact {x | φ x ≤ ENNReal.ofReal r}) :
    (∀ r : ℝ, 0 ≤ r → {x | φ x ≤ ENNReal.ofReal r} ≠ univ) ∧
      ¬ ∃ M : ℝ, ∀ x, φ x ≤ ENNReal.ofReal M := by
  have h1 : ∀ r : ℝ, 0 ≤ r → {x | φ x ≤ ENNReal.ofReal r} ≠ univ := by
    intro r hr heq
    exact hE ⟨by simpa [heq] using hsub r hr⟩
  refine ⟨h1, ?_⟩
  rintro ⟨M, hM⟩
  exact h1 (max M 0) (le_max_right _ _) (eq_univ_of_forall fun x =>
    (hM x).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- Lines 1036–1037: on a compact space, (ii) holds with any finite constant
potential. -/
theorem source_tensionII_const_of_compactSpace [CompactSpace E] (μ : ι → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] (c : ℝ≥0∞) (hc : c ≠ ∞) :
    Measurable (fun _ : E => c) ∧
      (∀ r : ℝ, 0 ≤ r → IsCompact {x : E | (fun _ : E => c) x ≤ ENNReal.ofReal r}) ∧
      (⨆ i, ∫⁻ _x, c ∂μ i) < ∞ := by
  refine ⟨measurable_const, fun r _ => isCompact_univ.of_isClosed_subset ?_ (subset_univ _), ?_⟩
  · by_cases h : c ≤ ENNReal.ofReal r
    · simp [h]
    · simp [h]
  · simp only [lintegral_const, measure_univ, mul_one]
    by_cases hι : Nonempty ι
    · rw [ciSup_const]; exact hc.lt_top
    · rw [not_nonempty_iff] at hι
      simp

omit [TopologicalSpace E] in
/-- Lines 1039–1043: the Markov estimate, for every real `r > 0`. -/
theorem source_tension_markov (μ : ι → Measure E) (φ : E → ℝ≥0∞) (hφ : Measurable φ)
    (r : ℝ) (hr : 0 < r) :
    (⨆ i, μ i {x | φ x ≤ ENNReal.ofReal r}ᶜ) ≤
      (⨆ i, ∫⁻ x, φ x ∂μ i) / ENNReal.ofReal r := by
  refine iSup_le fun i => ?_
  calc μ i {x | φ x ≤ ENNReal.ofReal r}ᶜ ≤ μ i {x | ENNReal.ofReal r ≤ φ x} := by
        refine measure_mono fun x hx => ?_
        simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hx ⊢
        exact hx.le
    _ ≤ (∫⁻ x, φ x ∂μ i) / ENNReal.ofReal r :=
        meas_ge_le_lintegral_div hφ.aemeasurable (ENNReal.ofReal_pos.2 hr).ne'
          ENNReal.ofReal_ne_top
    _ ≤ (⨆ i, ∫⁻ x, φ x ∂μ i) / ENNReal.ofReal r :=
        ENNReal.div_le_div_right (le_iSup (fun i => ∫⁻ x, φ x ∂μ i) i) _

/-- Lines 1040–1046, proof of (ii) ⇒ (i): with `C = sup_i ∫ φ dμ_i`,
`r_ε = C/ε` and `K_ε = {φ ≤ r_ε}`, one has `K_ε` compact and
`sup_i μ_i(K_εᶜ) ≤ ε` (including the degenerate case `C = 0`). -/
theorem source_tension_ii_imp_i (μ : ι → Measure E) (φ : E → ℝ≥0∞) (hφ : Measurable φ)
    (hsub : ∀ r : ℝ, 0 ≤ r → IsCompact {x | φ x ≤ ENNReal.ofReal r})
    (hC : (⨆ i, ∫⁻ x, φ x ∂μ i) < ∞) (ε : ℝ) (hε : 0 < ε) :
    IsCompact {x | φ x ≤ ENNReal.ofReal ((⨆ i, ∫⁻ x, φ x ∂μ i).toReal / ε)} ∧
      (⨆ i, μ i {x | φ x ≤ ENNReal.ofReal ((⨆ i, ∫⁻ x, φ x ∂μ i).toReal / ε)}ᶜ) ≤
        ENNReal.ofReal ε := by
  set C := ⨆ i, ∫⁻ x, φ x ∂μ i with hCdef
  refine ⟨hsub _ (div_nonneg ENNReal.toReal_nonneg hε.le), ?_⟩
  by_cases hC0 : C = 0
  · refine iSup_le fun i => le_of_eq_of_le ?_ zero_le
    have hi : ∫⁻ x, φ x ∂μ i = 0 := le_antisymm (hC0 ▸ le_iSup (fun i => ∫⁻ x, φ x ∂μ i) i)
      zero_le
    have hae := (lintegral_eq_zero_iff hφ).1 hi
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with x hx
    simp [hx]
  · have hCtop : C ≠ ∞ := hC.ne
    have hr : 0 < C.toReal / ε := div_pos (ENNReal.toReal_pos hC0 hCtop) hε
    refine (source_tension_markov μ φ hφ _ hr).trans (le_of_eq ?_)
    rw [← hCdef, ENNReal.ofReal_div_of_pos hε, ENNReal.ofReal_toReal hCtop]
    exact ENNReal.div_div_cancel hC0 hCtop

/-- Lines 1050–1051: `K'_n = ⋃_{k=1}^n K_k`. -/
def sourceTensionUnion (K : ℕ → Set E) (n : ℕ) : Set E := ⋃ k ∈ Finset.Icc 1 n, K k

/-- Line 1057: `φ = ∑_{n ≥ 1} 1_{K'_nᶜ}`. -/
noncomputable def sourceTensionPotential (K : ℕ → Set E) (x : E) : ℝ≥0∞ :=
  ∑' n : ℕ, (sourceTensionUnion K (n + 1))ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x

omit [MeasurableSpace E] [TopologicalSpace E] in
theorem sourceTensionUnion_mono (K : ℕ → Set E) : Monotone (sourceTensionUnion K) := by
  intro m n hmn x hx
  simp only [sourceTensionUnion, mem_iUnion, Finset.mem_Icc] at hx ⊢
  obtain ⟨k, ⟨h1, h2⟩, hx⟩ := hx
  exact ⟨k, ⟨h1, h2.trans hmn⟩, hx⟩

omit [MeasurableSpace E] [TopologicalSpace E] in
theorem subset_sourceTensionUnion (K : ℕ → Set E) {n : ℕ} (hn : 1 ≤ n) :
    K n ⊆ sourceTensionUnion K n := by
  intro x hx
  simp only [sourceTensionUnion, mem_iUnion, Finset.mem_Icc]
  exact ⟨n, ⟨hn, le_rfl⟩, hx⟩

/-- Lines 1048–1053: `K'_n` is compact, `(K'_n)` is increasing, and
`μ_i(K'_nᶜ) ≤ μ_i(K_{ε_n}ᶜ) ≤ ε_n`. -/
theorem source_tension_nested_unions [T2Space E] (μ : ι → Measure E) (K : ℕ → Set E)
    (hK : ∀ n, 1 ≤ n → IsCompact (K n)) (ε : ℕ → ℝ)
    (hμK : ∀ i n, 1 ≤ n → μ i (K n)ᶜ ≤ ENNReal.ofReal (ε n)) :
    (∀ n, IsCompact (sourceTensionUnion K n)) ∧ Monotone (sourceTensionUnion K) ∧
      ∀ i n, 1 ≤ n → μ i (sourceTensionUnion K n)ᶜ ≤ μ i (K n)ᶜ ∧
        μ i (K n)ᶜ ≤ ENNReal.ofReal (ε n) := by
  refine ⟨fun n => ?_, sourceTensionUnion_mono K, fun i n hn =>
    ⟨measure_mono (compl_subset_compl.2 (subset_sourceTensionUnion K hn)), hμK i n hn⟩⟩
  exact (Finset.Icc 1 n).isCompact_biUnion fun k hk => hK k (Finset.mem_Icc.1 hk).1

omit [MeasurableSpace E] [TopologicalSpace E] in
private theorem potential_ge_of_notMem (K : ℕ → Set E) (n : ℕ) (x : E)
    (hx : x ∉ sourceTensionUnion K n) : (n : ℝ≥0∞) ≤ sourceTensionPotential K x := by
  have hterm : ∀ j ∈ Finset.range n,
      (sourceTensionUnion K (j + 1))ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x = 1 := by
    intro j hj
    have hj' : j + 1 ≤ n := Finset.mem_range.1 hj
    have : x ∉ sourceTensionUnion K (j + 1) := fun h => hx (sourceTensionUnion_mono K hj' h)
    simp [this]
  calc (n : ℝ≥0∞) = ∑ j ∈ Finset.range n,
        (sourceTensionUnion K (j + 1))ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x := by
          rw [Finset.sum_congr rfl hterm]; simp
    _ ≤ sourceTensionPotential K x := ENNReal.sum_le_tsum _

omit [MeasurableSpace E] [TopologicalSpace E] in
private theorem potential_le_of_mem (K : ℕ → Set E) (n : ℕ) (x : E)
    (hx : x ∈ sourceTensionUnion K n) :
    sourceTensionPotential K x ≤ ((n - 1 : ℕ) : ℝ≥0∞) := by
  have hzero : ∀ j ∉ Finset.range (n - 1),
      (sourceTensionUnion K (j + 1))ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x = 0 := by
    intro j hj
    have hj' : n ≤ j + 1 := by simp only [Finset.mem_range, not_lt] at hj; omega
    have : x ∈ sourceTensionUnion K (j + 1) := sourceTensionUnion_mono K hj' hx
    simp [this]
  rw [sourceTensionPotential, tsum_eq_sum hzero]
  calc (∑ j ∈ Finset.range (n - 1),
        (sourceTensionUnion K (j + 1))ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x)
      ≤ ∑ j ∈ Finset.range (n - 1), (1 : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases h : x ∈ sourceTensionUnion K (j + 1) <;> simp [h]
    _ = ((n - 1 : ℕ) : ℝ≥0∞) := by simp

omit [MeasurableSpace E] [TopologicalSpace E] in
/-- Lines 1053–1059: for `x ∈ F = ⋃_n K'_n` there is `n_x ≥ 1` with
`x ∈ K'_m` for all `m ≥ n_x` and `φ(x) ≤ n_x - 1 < ∞`, while `φ = ∞` on `Fᶜ`. -/
theorem source_tension_potential_finite_iff (K : ℕ → Set E) :
    (∀ x ∈ ⋃ n, sourceTensionUnion K n, ∃ nx : ℕ, 1 ≤ nx ∧
      (∀ m, nx ≤ m → x ∈ sourceTensionUnion K m) ∧
      sourceTensionPotential K x ≤ ((nx - 1 : ℕ) : ℝ≥0∞) ∧ sourceTensionPotential K x < ∞) ∧
    (∀ x ∉ ⋃ n, sourceTensionUnion K n, sourceTensionPotential K x = ∞) := by
  constructor
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    refine ⟨max n 1, le_max_right _ _, fun m hm =>
      sourceTensionUnion_mono K ((le_max_left _ _).trans hm) hn, ?_⟩
    have h := potential_le_of_mem K (max n 1) x
      (sourceTensionUnion_mono K (le_max_left _ _) hn)
    exact ⟨h, h.trans_lt (ENNReal.natCast_lt_top _)⟩
  · intro x hx
    have hterm : ∀ j : ℕ,
        (sourceTensionUnion K (j + 1))ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x = 1 := by
      intro j
      have : x ∉ sourceTensionUnion K (j + 1) := fun h => hx (mem_iUnion.2 ⟨_, h⟩)
      simp [this]
    rw [sourceTensionPotential, tsum_congr hterm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

variable [BorelSpace E] [T2Space E]

/-- Line 1057: `φ` is measurable (and lower semicontinuous). -/
theorem source_tension_potential_measurable (K : ℕ → Set E)
    (hK : ∀ n, 1 ≤ n → IsCompact (K n)) :
    Measurable (sourceTensionPotential K) ∧ LowerSemicontinuous (sourceTensionPotential K) := by
  have hc := (source_tension_nested_unions (fun _ : Unit => (0 : Measure E)) K hK (fun _ => 0)
    (fun _ _ _ => by simp)).1
  constructor
  · exact Measurable.tsum fun n =>
      measurable_const.indicator (hc (n + 1)).isClosed.isOpen_compl.measurableSet
  · exact lowerSemicontinuous_tsum fun n =>
      (hc (n + 1)).isClosed.isOpen_compl.lowerSemicontinuous_indicator (by simp)

/-- Lines 1059–1061: `{φ ≤ n - 1} = K'_n` for every `n ≥ 1`, and every
finite-level sublevel set of `φ` is compact. -/
theorem source_tension_potential_sublevel (K : ℕ → Set E)
    (hK : ∀ n, 1 ≤ n → IsCompact (K n)) :
    (∀ n, 1 ≤ n → {x | sourceTensionPotential K x ≤ ((n - 1 : ℕ) : ℝ≥0∞)} =
      sourceTensionUnion K n) ∧
    ∀ r : ℝ, 0 ≤ r → IsCompact {x | sourceTensionPotential K x ≤ ENNReal.ofReal r} := by
  have hc := (source_tension_nested_unions (fun _ : Unit => (0 : Measure E)) K hK (fun _ => 0)
    (fun _ _ _ => by simp)).1
  have hlevel : ∀ n, 1 ≤ n → {x | sourceTensionPotential K x ≤ ((n - 1 : ℕ) : ℝ≥0∞)} =
      sourceTensionUnion K n := by
    intro n hn
    ext x
    constructor
    · intro hx
      by_contra hxK
      have h := potential_ge_of_notMem K n x hxK
      have hlt : ((n - 1 : ℕ) : ℝ≥0∞) < (n : ℝ≥0∞) := by exact_mod_cast (by omega)
      exact (not_le_of_gt hlt) (h.trans hx)
    · exact potential_le_of_mem K n x
  refine ⟨hlevel, fun r _ => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge r
  have hsub : {x | sourceTensionPotential K x ≤ ENNReal.ofReal r} ⊆ sourceTensionUnion K (N + 1) := by
    rw [← hlevel (N + 1) (by omega)]
    intro x hx
    simp only [mem_ofPred_eq, Nat.add_sub_cancel] at hx ⊢
    exact hx.trans (by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hN)
  exact (hc (N + 1)).of_isClosed_subset
    ((source_tension_potential_measurable K hK).2.isClosed_preimage _) hsub

/-- Lines 1062–1066: `sup_i ∫ φ dμ_i ≤ ∑_{n≥1} ε_n < ∞`. -/
theorem source_tension_potential_integral_bound (μ : ι → Measure E) (K : ℕ → Set E)
    (hK : ∀ n, 1 ≤ n → IsCompact (K n)) (ε : ℕ → ℝ) (hε0 : ∀ n, 1 ≤ n → 0 ≤ ε n)
    (hεs : Summable fun n => ε (n + 1))
    (hμK : ∀ i n, 1 ≤ n → μ i (K n)ᶜ ≤ ENNReal.ofReal (ε n)) :
    (⨆ i, ∫⁻ x, sourceTensionPotential K x ∂μ i) ≤ ENNReal.ofReal (∑' n, ε (n + 1)) ∧
      (⨆ i, ∫⁻ x, sourceTensionPotential K x ∂μ i) < ∞ := by
  obtain ⟨hc, -, hle⟩ := source_tension_nested_unions μ K hK ε hμK
  have hbound : (⨆ i, ∫⁻ x, sourceTensionPotential K x ∂μ i) ≤
      ENNReal.ofReal (∑' n, ε (n + 1)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => hε0 (n + 1) (by omega)) hεs]
    refine iSup_le fun i => ?_
    unfold sourceTensionPotential
    rw [lintegral_tsum fun n =>
      (measurable_const.indicator (hc (n + 1)).isClosed.isOpen_compl.measurableSet).aemeasurable]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [lintegral_indicator_const (hc (n + 1)).isClosed.isOpen_compl.measurableSet, one_mul]
    exact (hle i (n + 1) (by omega)).1.trans (hle i (n + 1) (by omega)).2
  exact ⟨hbound, hbound.trans_lt ENNReal.ofReal_lt_top⟩

/-- Lines 1048–1067, proof of (i) ⇒ (ii) for an arbitrary summable sequence
of positive reals `ε_n`: the compacts `K_{ε_n}` given by (i) produce the
potential `φ = ∑_{n ≥ 1} 1_{K'_nᶜ}` witnessing (ii). -/
theorem source_tension_i_imp_ii (μ : ι → Measure E) (hI : SourceTensionI μ)
    (ε : ℕ → ℝ) (hε : ∀ n, 1 ≤ n → 0 < ε n) (hεs : Summable fun n => ε (n + 1)) :
    ∃ K : ℕ → Set E, (∀ n, 1 ≤ n → IsCompact (K n) ∧ (⨆ i, μ i (K n)ᶜ) ≤ ENNReal.ofReal (ε n)) ∧
      Measurable (sourceTensionPotential K) ∧
      (∀ r : ℝ, 0 ≤ r → IsCompact {x | sourceTensionPotential K x ≤ ENNReal.ofReal r}) ∧
      (⨆ i, ∫⁻ x, sourceTensionPotential K x ∂μ i) ≤ ENNReal.ofReal (∑' n, ε (n + 1)) ∧
      (⨆ i, ∫⁻ x, sourceTensionPotential K x ∂μ i) < ∞ := by
  classical
  let K : ℕ → Set E := fun n =>
    if h : 1 ≤ n then (hI (ε n) (hε n h)).choose else ∅
  have hKspec : ∀ n, 1 ≤ n → IsCompact (K n) ∧ (⨆ i, μ i (K n)ᶜ) ≤ ENNReal.ofReal (ε n) := by
    intro n hn
    simp only [K, hn, ↓reduceDIte]
    exact (hI (ε n) (hε n hn)).choose_spec
  have hKc : ∀ n, 1 ≤ n → IsCompact (K n) := fun n hn => (hKspec n hn).1
  have hμK : ∀ i n, 1 ≤ n → μ i (K n)ᶜ ≤ ENNReal.ofReal (ε n) := fun i n hn =>
    (le_iSup (fun i => μ i (K n)ᶜ) i).trans (hKspec n hn).2
  obtain ⟨hb, hlt⟩ := source_tension_potential_integral_bound μ K hKc ε
    (fun n hn => (hε n hn).le) hεs hμK
  exact ⟨K, hKspec, (source_tension_potential_measurable K hKc).1,
    (source_tension_potential_sublevel K hKc).2, hb, hlt⟩

end Proof

end ProSto.Basics
