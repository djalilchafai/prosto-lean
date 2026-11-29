import ProSto.Martingales.L2BoundedSourceTheorem
import ProSto.Martingales.SourceBracketRemarks

/-!
# Lines 1410–1418: cross brackets and the Hilbert space of `L²`-bounded martingales

Source (ch-martingales.tex:1410–1418): for two square-integrable martingales of the same
filtration, `(M_n M'_n)` is adapted and integrable and its compensator is
`⟨M,M'⟩_n = ¼(⟨M+M'⟩_n - ⟨M-M'⟩_n)` (accepted:
`source_cross_bracket_polarization`); "dans la même veine", for a fixed filtration, the set
of martingales bounded in `L²` is a Hilbert space for the inner product
`⟨M,M'⟩ := E(M_0 M'_0) + E(⟨M,M'⟩_∞)`.

Precise reading (the quotient).  On raw processes the form is only positive
semidefinite: `⟨M,M⟩ = 0` iff `M_n = 0` a.s. for every `n`.  The Hilbert space is the set
`H` of `L²`-bounded martingales modulo *simultaneous a.e. equality*
(`SourceAEEqProcess`: `M_n = M'_n` a.s. for all `n`).  We prove, for a fixed filtered
probability space:

* `H` is a real vector space of processes (`source_l2BoundedMartingale_add`, `_smul`,
  `_zero`, `_sub`);
* `⟨M,M'⟩_∞ := lim_n ⟨M,M'⟩_n` exists a.s. and is integrable, so `E(⟨M,M'⟩_∞)` is a genuine
  integral (`source_cross_bracket_limit`);
* the terminal map `M ↦ M_∞ = lim_n M_n` is linear, its kernel is exactly simultaneous
  a.e. equality, it is onto `L²(Ω, ⋁_n ℱ_n, P)`, and `⟨M,M'⟩ = E(M_∞ M'_∞)`
  (`source_l2BoundedMartingale_inner_eq_terminal`); hence the form is well defined on the
  quotient, symmetric, bilinear, positive definite there
  (`source_l2BoundedMartingale_inner_self_eq_zero_iff`);
* completeness (`source_l2BoundedMartingale_complete`): every Cauchy sequence for the
  seminorm `⟨M - M', M - M'⟩^{1/2}` converges to an `L²`-bounded martingale.

The terminal map identifies `H/∼` isometrically with the closed subspace of
`ℱ_∞`-measurable classes of `L²`, the route of the source (via `martborL2`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A martingale bounded in `L²`: martingale, square-integrable, `sup_n E(M_n²) < ∞`. -/
def SourceL2BoundedMartingale (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (M : ℕ → Ω → ℝ) :
    Prop :=
  Martingale M ℱ μ ∧ (∀ n, MemLp (M n) 2 μ) ∧ UniformSecondMomentBound μ M

/-- Simultaneous almost-sure equality of two processes (the quotient relation). -/
def SourceAEEqProcess (μ : Measure Ω) (M M' : ℕ → Ω → ℝ) : Prop :=
  ∀ n, M n =ᵐ[μ] M' n

/-- The terminal value `M_∞(ω) = lim_n M_n(ω)` (pointwise limit; it is the a.s. limit of
`martborL2` for an `L²`-bounded martingale). -/
noncomputable def sourceTerminal (M : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  limUnder atTop (fun n => M n ω)

/-- `⟨M,M'⟩_∞ := ¼(⟨M+M'⟩_∞ - ⟨M-M'⟩_∞)`, the limit of the polarised cross bracket. -/
noncomputable def sourceCrossBracketInfinity (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (M M' : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  1 / 4 * ((obliqueBracketInfinity (μ := μ) ℱ (M + M') ω).toReal -
    (obliqueBracketInfinity (μ := μ) ℱ (M - M') ω).toReal)

/-- The source inner product `⟨M,M'⟩ := E(M_0 M'_0) + E(⟨M,M'⟩_∞)`. -/
noncomputable def sourceMartingaleInner (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (M M' : ℕ → Ω → ℝ) : ℝ :=
  ∫ ω, M 0 ω * M' 0 ω ∂μ + ∫ ω, sourceCrossBracketInfinity ℱ μ M M' ω ∂μ

variable {μ : Measure Ω}

/-! ### Basic facts -/

theorem integral_sq_condExp_le [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, (μ[f | m] ω) ^ 2 ∂μ ≤ ∫ ω, f ω ^ 2 ∂μ := by
  have hc : MemLp (μ[f | m]) 2 μ := hf.condExp one_le_two
  have key : ∀ {g : Ω → ℝ} (hg : MemLp g 2 μ),
      ∫ ω, g ω ^ 2 ∂μ = ((eLpNorm g 2 μ).toReal) ^ 2 := by
    intro g hg
    rw [← Lp.norm_toLp g hg, l2Source_norm_sq_eq_integral_sq]
    exact integral_congr_ae (by filter_upwards [hg.coeFn_toLp] with ω hω; rw [hω])
  rw [key hf, key hc]
  have hle := eLpNorm_condExp_le_eLpNorm (μ := μ) (m := m) f one_le_two
  have h1 : (eLpNorm (μ[f | m]) 2 μ).toReal ≤ (eLpNorm f 2 μ).toReal :=
    ENNReal.toReal_mono hf.eLpNorm_ne_top hle
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2

theorem sourceTerminal_eq_of_tendsto {M : ℕ → Ω → ℝ} {L : Ω → ℝ}
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) :
    sourceTerminal M =ᵐ[μ] L := by
  filter_upwards [h] with ω hω
  exact hω.limUnder_eq

theorem sourceTerminal_zero : sourceTerminal (0 : ℕ → Ω → ℝ) = 0 := by
  funext ω
  exact (tendsto_const_nhds (x := (0 : ℝ))).limUnder_eq

/-- The `martborL2` package for the terminal value. -/
theorem source_l2BoundedMartingale_terminal [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {M : ℕ → Ω → ℝ} (hM : SourceL2BoundedMartingale ℱ μ M) :
    MemLp (sourceTerminal M) 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (sourceTerminal M ω))) ∧
      Tendsto (fun n => eLpNorm (M n - sourceTerminal M) 1 μ) atTop (𝓝 0) ∧
      ENNRealMemL1 μ (obliqueBracketInfinity (μ := μ) ℱ M) ∧
      (∫ ω, M 0 ω ^ 2 ∂μ) + ∫ ω, (obliqueBracketInfinity (μ := μ) ℱ M ω).toReal ∂μ =
        ∫ ω, sourceTerminal M ω ^ 2 ∂μ := by
  obtain ⟨hmart, hL2, hU⟩ := hM
  have hBound := (secondMomentSup_lt_top_iff_uniformBound M hL2).mpr hU
  obtain ⟨L, hL, hAE, -, hL1, -, hBr, hEn⟩ :=
    l2Bounded_martingale_full_source_theorem ℱ M hmart hBound
  have hT : sourceTerminal M =ᵐ[μ] L := sourceTerminal_eq_of_tendsto hAE
  refine ⟨hL.ae_eq hT.symm, ?_, ?_, hBr, ?_⟩
  · filter_upwards [hAE, hT] with ω h1 h2
    rw [h2]; exact h1
  · refine hL1.congr fun n => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [hT] with ω hω
    simp [hω]
  · have : ∫ ω, sourceTerminal M ω ^ 2 ∂μ = ∫ ω, L ω ^ 2 ∂μ :=
      integral_congr_ae (by filter_upwards [hT] with ω hω; rw [hω])
    rw [this]; linarith

theorem source_l2BoundedMartingale_terminal_aestronglyMeasurable
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {M : ℕ → Ω → ℝ}
    (hM : SourceL2BoundedMartingale ℱ μ M) :
    AEStronglyMeasurable[⨆ n, ℱ n] (sourceTerminal M) μ := by
  have hf : ∀ n, StronglyMeasurable[⨆ n, ℱ n] (M n) := fun n =>
    (hM.1.stronglyAdapted n).mono (le_iSup (fun i => ℱ i) n)
  exact (@StronglyMeasurable.limUnder _ _ _ (⨆ n, ℱ n) _ _ atTop _ _ _ _ hf).aestronglyMeasurable

/-- `M_n = E(M_∞ | ℱ_n)` a.s. -/
theorem source_l2BoundedMartingale_eq_condExp_terminal [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {M : ℕ → Ω → ℝ} (hM : SourceL2BoundedMartingale ℱ μ M) (n : ℕ) :
    M n =ᵐ[μ] μ[sourceTerminal M | ℱ n] := by
  obtain ⟨hT, -, hL1, -⟩ := source_l2BoundedMartingale_terminal ℱ hM
  exact hM.1.eq_condExp_of_tendsto_eLpNorm (hT.integrable one_le_two) hL1 n

/-! ### `H` is a vector space -/

theorem source_l2BoundedMartingale_zero [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) :
    SourceL2BoundedMartingale ℱ μ (0 : ℕ → Ω → ℝ) := by
  refine ⟨martingale_zero _ _ _, fun n => MemLp.zero, 0, fun n => ?_⟩
  simp

theorem source_l2BoundedMartingale_add [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {M M' : ℕ → Ω → ℝ} (hM : SourceL2BoundedMartingale ℱ μ M)
    (hM' : SourceL2BoundedMartingale ℱ μ M') :
    SourceL2BoundedMartingale ℱ μ (M + M') := by
  obtain ⟨h1, h2, C, hC⟩ := hM
  obtain ⟨h1', h2', C', hC'⟩ := hM'
  refine ⟨h1.add h1', fun n => (h2 n).add (h2' n), 2 * C + 2 * C', fun n => ?_⟩
  have hle : ∫ ω, (M + M') n ω ^ 2 ∂μ ≤ ∫ ω, (2 * M n ω ^ 2 + 2 * M' n ω ^ 2) ∂μ := by
    refine integral_mono ((h2 n).add (h2' n)).integrable_sq
      (((h2 n).integrable_sq.const_mul 2).add ((h2' n).integrable_sq.const_mul 2)) ?_
    intro ω
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (M n ω - M' n ω)]
  rw [integral_add ((h2 n).integrable_sq.const_mul 2) ((h2' n).integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at hle
  linarith [hC n, hC' n]

theorem source_l2BoundedMartingale_smul [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (c : ℝ) {M : ℕ → Ω → ℝ} (hM : SourceL2BoundedMartingale ℱ μ M) :
    SourceL2BoundedMartingale ℱ μ (c • M) := by
  obtain ⟨h1, h2, C, hC⟩ := hM
  refine ⟨h1.smul c, fun n => (h2 n).const_smul c, c ^ 2 * C, fun n => ?_⟩
  have : ∫ ω, (c • M) n ω ^ 2 ∂μ = c ^ 2 * ∫ ω, M n ω ^ 2 ∂μ := by
    rw [← integral_const_mul]
    congr 1; funext ω; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (hC n) (sq_nonneg c)

theorem source_l2BoundedMartingale_sub [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {M M' : ℕ → Ω → ℝ} (hM : SourceL2BoundedMartingale ℱ μ M)
    (hM' : SourceL2BoundedMartingale ℱ μ M') :
    SourceL2BoundedMartingale ℱ μ (M - M') := by
  have h := source_l2BoundedMartingale_add ℱ hM (source_l2BoundedMartingale_smul ℱ (-1) hM')
  have he : M + (-1 : ℝ) • M' = M - M' := by
    funext n ω; simp [sub_eq_add_neg]
  rwa [he] at h

/-! ### Linearity and kernel of the terminal map -/

theorem sourceTerminal_add [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {M M' : ℕ → Ω → ℝ} (hM : SourceL2BoundedMartingale ℱ μ M)
    (hM' : SourceL2BoundedMartingale ℱ μ M') :
    sourceTerminal (M + M') =ᵐ[μ] sourceTerminal M + sourceTerminal M' := by
  obtain ⟨-, h, -⟩ := source_l2BoundedMartingale_terminal ℱ hM
  obtain ⟨-, h', -⟩ := source_l2BoundedMartingale_terminal ℱ hM'
  apply sourceTerminal_eq_of_tendsto
  filter_upwards [h, h'] with ω a b
  simpa using a.add b

theorem sourceTerminal_smul [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (c : ℝ)
    {M : ℕ → Ω → ℝ} (hM : SourceL2BoundedMartingale ℱ μ M) :
    sourceTerminal (c • M) =ᵐ[μ] c • sourceTerminal M := by
  obtain ⟨-, h, -⟩ := source_l2BoundedMartingale_terminal ℱ hM
  apply sourceTerminal_eq_of_tendsto
  filter_upwards [h] with ω a
  simpa using a.const_mul c

theorem sourceTerminal_sub [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {M M' : ℕ → Ω → ℝ} (hM : SourceL2BoundedMartingale ℱ μ M)
    (hM' : SourceL2BoundedMartingale ℱ μ M') :
    sourceTerminal (M - M') =ᵐ[μ] sourceTerminal M - sourceTerminal M' := by
  obtain ⟨-, h, -⟩ := source_l2BoundedMartingale_terminal ℱ hM
  obtain ⟨-, h', -⟩ := source_l2BoundedMartingale_terminal ℱ hM'
  apply sourceTerminal_eq_of_tendsto
  filter_upwards [h, h'] with ω a b
  simpa using a.sub b

/-- The kernel of the terminal map is exactly simultaneous a.e. equality. -/
theorem source_terminal_ae_eq_iff [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {M M' : ℕ → Ω → ℝ} (hM : SourceL2BoundedMartingale ℱ μ M)
    (hM' : SourceL2BoundedMartingale ℱ μ M') :
    sourceTerminal M =ᵐ[μ] sourceTerminal M' ↔ SourceAEEqProcess μ M M' := by
  constructor
  · intro h n
    exact (source_l2BoundedMartingale_eq_condExp_terminal ℱ hM n).trans
      ((condExp_congr_ae h).trans (source_l2BoundedMartingale_eq_condExp_terminal ℱ hM' n).symm)
  · intro h
    obtain ⟨-, ha, -⟩ := source_l2BoundedMartingale_terminal ℱ hM
    obtain ⟨-, hb, -⟩ := source_l2BoundedMartingale_terminal ℱ hM'
    filter_upwards [ha, hb, ae_all_iff.mpr h] with ω a b e
    refine tendsto_nhds_unique a ?_
    exact b.congr fun n => (e n).symm

/-! ### The cross bracket at infinity and the inner product -/

theorem source_bracket_tendsto_toReal [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {M : ℕ → Ω → ℝ} (hM : SourceL2BoundedMartingale ℱ μ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => obliqueBracket ℱ μ M n ω) atTop
      (𝓝 (obliqueBracketInfinity (μ := μ) ℱ M ω).toReal) := by
  obtain ⟨-, -, -, hBr, -⟩ := source_l2BoundedMartingale_terminal ℱ hM
  filter_upwards [obliqueBracketENNReal_tendsto_infinity_ae (μ := μ) ℱ M, hBr.1,
    obliqueBracket_increasing_and_nonneg_ae (μ := μ) ℱ M] with ω hB hBf hnn
  have h := (ENNReal.tendsto_toReal hBf).comp hB
  refine h.congr fun n => ?_
  simp [Function.comp_apply, ENNReal.toReal_ofReal (hnn.2 n)]

/-- `⟨M,M'⟩_n` (the compensator of `MM'`, equal a.s. to `¼(⟨M+M'⟩_n - ⟨M-M'⟩_n)`) converges
a.s. to `⟨M,M'⟩_∞`, which is integrable. -/
theorem source_cross_bracket_limit [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {M M' : ℕ → Ω → ℝ} (hM : SourceL2BoundedMartingale ℱ μ M)
    (hM' : SourceL2BoundedMartingale ℱ μ M') :
    Integrable (sourceCrossBracketInfinity ℱ μ M M') μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => 1 / 4 * (obliqueBracket ℱ μ (M + M') n ω -
        obliqueBracket ℱ μ (M - M') n ω)) atTop (𝓝 (sourceCrossBracketInfinity ℱ μ M M' ω))) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => doobExistencePredictablePart ℱ μ
        (fun k ω => M k ω * M' k ω) n ω) atTop (𝓝 (sourceCrossBracketInfinity ℱ μ M M' ω))) := by
  have hS := source_l2BoundedMartingale_add ℱ hM hM'
  have hD := source_l2BoundedMartingale_sub ℱ hM hM'
  obtain ⟨-, -, -, hBS, -⟩ := source_l2BoundedMartingale_terminal ℱ hS
  obtain ⟨-, -, -, hBD, -⟩ := source_l2BoundedMartingale_terminal ℱ hD
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => 1 / 4 * (obliqueBracket ℱ μ (M + M') n ω -
      obliqueBracket ℱ μ (M - M') n ω)) atTop (𝓝 (sourceCrossBracketInfinity ℱ μ M M' ω)) := by
    filter_upwards [source_bracket_tendsto_toReal ℱ hS, source_bracket_tendsto_toReal ℱ hD]
      with ω a b
    exact (a.sub b).const_mul _
  refine ⟨(hBS.2.sub hBD.2).const_mul _, hlim, ?_⟩
  have hpol := (source_cross_bracket_polarization ℱ M M' hM.1 hM'.1 hM.2.1 hM'.2.1).2.2.2
  filter_upwards [hlim, ae_all_iff.mpr hpol] with ω a e
  exact a.congr fun n => (e n).symm

/-- The source inner product equals `E(M_∞ M'_∞)`. -/
theorem source_l2BoundedMartingale_inner_eq_terminal [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {M M' : ℕ → Ω → ℝ} (hM : SourceL2BoundedMartingale ℱ μ M)
    (hM' : SourceL2BoundedMartingale ℱ μ M') :
    sourceMartingaleInner ℱ μ M M' = ∫ ω, sourceTerminal M ω * sourceTerminal M' ω ∂μ := by
  have hS := source_l2BoundedMartingale_add ℱ hM hM'
  have hD := source_l2BoundedMartingale_sub ℱ hM hM'
  obtain ⟨hTM, -⟩ := source_l2BoundedMartingale_terminal ℱ hM
  obtain ⟨hTM', -⟩ := source_l2BoundedMartingale_terminal ℱ hM'
  obtain ⟨-, -, -, hBS, hES⟩ := source_l2BoundedMartingale_terminal ℱ hS
  obtain ⟨-, -, -, hBD, hED⟩ := source_l2BoundedMartingale_terminal ℱ hD
  have hTS := sourceTerminal_add ℱ hM hM'
  have hTD := sourceTerminal_sub ℱ hM hM'
  have i0 := hM.2.1 0
  have i0' := hM'.2.1 0
  have e1 : ∫ ω, M 0 ω * M' 0 ω ∂μ =
      1 / 4 * (∫ ω, (M + M') 0 ω ^ 2 ∂μ - ∫ ω, (M - M') 0 ω ^ 2 ∂μ) := by
    have := integral_sub (i0.add i0').integrable_sq (i0.sub i0').integrable_sq
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    rw [← this, ← integral_const_mul]
    congr 1; funext ω; ring
  have e2 : ∫ ω, sourceCrossBracketInfinity ℱ μ M M' ω ∂μ =
      1 / 4 * (∫ ω, (obliqueBracketInfinity (μ := μ) ℱ (M + M') ω).toReal ∂μ -
        ∫ ω, (obliqueBracketInfinity (μ := μ) ℱ (M - M') ω).toReal ∂μ) := by
    rw [← integral_sub hBS.2 hBD.2, ← integral_const_mul]
    rfl
  have e3 : ∫ ω, sourceTerminal (M + M') ω ^ 2 ∂μ =
      ∫ ω, (sourceTerminal M ω + sourceTerminal M' ω) ^ 2 ∂μ :=
    integral_congr_ae (by filter_upwards [hTS] with ω h; rw [h]; rfl)
  have e4 : ∫ ω, sourceTerminal (M - M') ω ^ 2 ∂μ =
      ∫ ω, (sourceTerminal M ω - sourceTerminal M' ω) ^ 2 ∂μ :=
    integral_congr_ae (by filter_upwards [hTD] with ω h; rw [h]; rfl)
  have e5 : ∫ ω, sourceTerminal M ω * sourceTerminal M' ω ∂μ =
      1 / 4 * (∫ ω, (sourceTerminal M ω + sourceTerminal M' ω) ^ 2 ∂μ -
        ∫ ω, (sourceTerminal M ω - sourceTerminal M' ω) ^ 2 ∂μ) := by
    have := integral_sub (hTM.add hTM').integrable_sq (hTM.sub hTM').integrable_sq
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    rw [← this, ← integral_const_mul]
    congr 1; funext ω; ring
  unfold sourceMartingaleInner
  rw [e1, e2, e5, ← e3, ← e4]
  linarith

/-! ### Hilbert structure -/

/-- Symmetry and bilinearity of the source inner product on `H`. -/
theorem source_l2BoundedMartingale_inner_symm_bilinear [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {M M' M'' : ℕ → Ω → ℝ} (hM : SourceL2BoundedMartingale ℱ μ M)
    (hM' : SourceL2BoundedMartingale ℱ μ M') (hM'' : SourceL2BoundedMartingale ℱ μ M'')
    (a b : ℝ) :
    sourceMartingaleInner ℱ μ M M' = sourceMartingaleInner ℱ μ M' M ∧
      sourceMartingaleInner ℱ μ (a • M + b • M') M'' =
        a * sourceMartingaleInner ℱ μ M M'' + b * sourceMartingaleInner ℱ μ M' M'' := by
  have haM := source_l2BoundedMartingale_smul ℱ a hM
  have hbM' := source_l2BoundedMartingale_smul ℱ b hM'
  have hsum := source_l2BoundedMartingale_add ℱ haM hbM'
  obtain ⟨hT, -⟩ := source_l2BoundedMartingale_terminal ℱ hM
  obtain ⟨hT', -⟩ := source_l2BoundedMartingale_terminal ℱ hM'
  obtain ⟨hT'', -⟩ := source_l2BoundedMartingale_terminal ℱ hM''
  refine ⟨?_, ?_⟩
  · rw [source_l2BoundedMartingale_inner_eq_terminal ℱ hM hM',
      source_l2BoundedMartingale_inner_eq_terminal ℱ hM' hM]
    simp_rw [mul_comm]
  · rw [source_l2BoundedMartingale_inner_eq_terminal ℱ hsum hM'',
      source_l2BoundedMartingale_inner_eq_terminal ℱ hM hM'',
      source_l2BoundedMartingale_inner_eq_terminal ℱ hM' hM'']
    have hTs : sourceTerminal (a • M + b • M') =ᵐ[μ]
        fun ω => a * sourceTerminal M ω + b * sourceTerminal M' ω := by
      filter_upwards [sourceTerminal_add ℱ haM hbM', sourceTerminal_smul ℱ a hM,
        sourceTerminal_smul ℱ b hM'] with ω h1 h2 h3
      rw [h1]; simp only [Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul]
    have hc : ∫ ω, sourceTerminal (a • M + b • M') ω * sourceTerminal M'' ω ∂μ =
        ∫ ω, (a * sourceTerminal M ω + b * sourceTerminal M' ω) * sourceTerminal M'' ω ∂μ :=
      integral_congr_ae (by filter_upwards [hTs] with ω h; rw [h])
    rw [hc, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (((hT.integrable_mul hT'').const_mul a).congr (by rfl))
        (((hT'.integrable_mul hT'').const_mul b).congr (by rfl))]
    congr 1; funext ω; ring

/-- Well defined on the quotient. -/
theorem source_l2BoundedMartingale_inner_congr [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {M M' N N' : ℕ → Ω → ℝ} (hM : SourceL2BoundedMartingale ℱ μ M)
    (hM' : SourceL2BoundedMartingale ℱ μ M') (hN : SourceL2BoundedMartingale ℱ μ N)
    (hN' : SourceL2BoundedMartingale ℱ μ N') (h : SourceAEEqProcess μ M N)
    (h' : SourceAEEqProcess μ M' N') :
    sourceMartingaleInner ℱ μ M M' = sourceMartingaleInner ℱ μ N N' := by
  rw [source_l2BoundedMartingale_inner_eq_terminal ℱ hM hM',
    source_l2BoundedMartingale_inner_eq_terminal ℱ hN hN']
  exact integral_congr_ae (((source_terminal_ae_eq_iff ℱ hM hN).mpr h).mul
    ((source_terminal_ae_eq_iff ℱ hM' hN').mpr h'))

/-- Positivity, and definiteness exactly modulo simultaneous a.e. equality. -/
theorem source_l2BoundedMartingale_inner_self_eq_zero_iff [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {M : ℕ → Ω → ℝ} (hM : SourceL2BoundedMartingale ℱ μ M) :
    0 ≤ sourceMartingaleInner ℱ μ M M ∧
      (sourceMartingaleInner ℱ μ M M = 0 ↔ SourceAEEqProcess μ M 0) := by
  obtain ⟨hT, -⟩ := source_l2BoundedMartingale_terminal ℱ hM
  rw [source_l2BoundedMartingale_inner_eq_terminal ℱ hM hM]
  refine ⟨integral_nonneg fun ω => mul_self_nonneg _, ?_⟩
  rw [← source_terminal_ae_eq_iff ℱ hM (source_l2BoundedMartingale_zero ℱ),
    sourceTerminal_zero,
    integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _) (hT.integrable_mul hT)]
  constructor
  · intro h
    filter_upwards [h] with ω hω
    simpa using hω
  · intro h
    filter_upwards [h] with ω hω
    simp [hω]

/-- Surjectivity of the terminal map onto `L²(Ω, ⋁ ℱ_n, P)`: `M_n := E(X | ℱ_n)`. -/
theorem source_l2BoundedMartingale_of_terminal [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    SourceL2BoundedMartingale ℱ μ (fun n => μ[X | ℱ n]) ∧
      sourceTerminal (fun n => μ[X | ℱ n]) =ᵐ[μ] μ[X | ⨆ n, ℱ n] ∧
      (AEStronglyMeasurable[⨆ n, ℱ n] X μ →
        sourceTerminal (fun n => μ[X | ℱ n]) =ᵐ[μ] X) := by
  have hT := sourceTerminal_eq_of_tendsto (tendsto_ae_condExp (μ := μ) (ℱ := ℱ) X)
  refine ⟨⟨martingale_condExp X ℱ μ, fun n => hX.condExp one_le_two,
    ∫ ω, X ω ^ 2 ∂μ, fun n => integral_sq_condExp_le hX⟩, hT, fun hXm => ?_⟩
  exact hT.trans (condExp_of_aestronglyMeasurable' (iSup_le fun n => ℱ.le n) hXm
    (hX.integrable one_le_two))

/-- Completeness: a Cauchy sequence of `L²`-bounded martingales for the seminorm
`⟨M - M', M - M'⟩^{1/2}` converges to an `L²`-bounded martingale. -/
theorem source_l2BoundedMartingale_complete [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (Mseq : ℕ → ℕ → Ω → ℝ)
    (hH : ∀ j, SourceL2BoundedMartingale ℱ μ (Mseq j))
    (hCauchy : ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N,
      sourceMartingaleInner ℱ μ (Mseq j - Mseq k) (Mseq j - Mseq k) < ε) :
    ∃ M, SourceL2BoundedMartingale ℱ μ M ∧
      Tendsto (fun j => sourceMartingaleInner ℱ μ (Mseq j - M) (Mseq j - M)) atTop (𝓝 0) := by
  have hTj (j : ℕ) := (source_l2BoundedMartingale_terminal ℱ (hH j)).1
  let F : ℕ → Lp ℝ 2 μ := fun j => (hTj j).toLp (sourceTerminal (Mseq j))
  -- the inner product of a difference is the squared `L²` distance of terminal values
  have hdist (j : ℕ) {N : ℕ → Ω → ℝ} (hN : SourceL2BoundedMartingale ℱ μ N) (G : Lp ℝ 2 μ)
      (hG : (G : Ω → ℝ) =ᵐ[μ] sourceTerminal N) :
      sourceMartingaleInner ℱ μ (Mseq j - N) (Mseq j - N) = ‖F j - G‖ ^ 2 := by
    have hD := source_l2BoundedMartingale_sub ℱ (hH j) hN
    rw [source_l2BoundedMartingale_inner_eq_terminal ℱ hD hD, l2Source_norm_sq_eq_integral_sq]
    refine integral_congr_ae ?_
    filter_upwards [sourceTerminal_sub ℱ (hH j) hN, Lp.coeFn_sub (F j) G,
      (hTj j).coeFn_toLp, hG] with ω h1 h2 h3 h4
    rw [h1, h2]; simp only [Pi.sub_apply, F]; rw [h3, h4]; ring
  have hFF (j k : ℕ) : sourceMartingaleInner ℱ μ (Mseq j - Mseq k) (Mseq j - Mseq k) =
      ‖F j - F k‖ ^ 2 := hdist j (hH k) (F k) (hTj k).coeFn_toLp
  have hcs : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hCauchy (ε ^ 2) (by positivity)
    refine ⟨N, fun j hj k hk => ?_⟩
    have h := hN j hj k hk
    rw [hFF, dist_eq_norm] at *
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcs
  let X : Ω → ℝ := (G : Ω → ℝ)
  have hX : MemLp X 2 μ := Lp.memLp G
  obtain ⟨hMH, hMT, -⟩ := source_l2BoundedMartingale_of_terminal ℱ hX
  refine ⟨fun n => μ[X | ℱ n], hMH, ?_⟩
  -- squeeze `0 ≤ inner ≤ ‖F j - G‖²`
  have hbound (j : ℕ) : sourceMartingaleInner ℱ μ (Mseq j - fun n => μ[X | ℱ n])
      (Mseq j - fun n => μ[X | ℱ n]) ≤ ‖F j - G‖ ^ 2 := by
    have hD := source_l2BoundedMartingale_sub ℱ (hH j) hMH
    have hm : (⨆ n, ℱ n) ≤ mΩ := iSup_le fun n => ℱ.le n
    have hTjm := condExp_of_aestronglyMeasurable' hm
      (source_l2BoundedMartingale_terminal_aestronglyMeasurable ℱ (hH j))
      ((hTj j).integrable one_le_two)
    rw [source_l2BoundedMartingale_inner_eq_terminal ℱ hD hD, l2Source_norm_sq_eq_integral_sq]
    have hdiff : MemLp (sourceTerminal (Mseq j) - X) 2 μ := (hTj j).sub hX
    calc ∫ ω, sourceTerminal (Mseq j - fun n => μ[X | ℱ n]) ω *
          sourceTerminal (Mseq j - fun n => μ[X | ℱ n]) ω ∂μ
        = ∫ ω, (μ[sourceTerminal (Mseq j) - X | ⨆ n, ℱ n] ω) ^ 2 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [sourceTerminal_sub ℱ (hH j) hMH, hMT, hTjm,
            condExp_sub ((hTj j).integrable one_le_two) (hX.integrable one_le_two)
              (⨆ n, ℱ n) (μ := μ)] with ω h1 h2 h3 h4
          rw [h1, h4]; simp only [Pi.sub_apply]; rw [h2, h3]; ring
      _ ≤ ∫ ω, (sourceTerminal (Mseq j) - X) ω ^ 2 ∂μ := integral_sq_condExp_le hdiff
      _ = ∫ ω, (F j - G : Lp ℝ 2 μ) ω ^ 2 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (F j) G, (hTj j).coeFn_toLp] with ω h1 h2
          rw [h1]; simp only [Pi.sub_apply, F, X]; rw [h2]
  have hlim : Tendsto (fun j => ‖F j - G‖ ^ 2) atTop (𝓝 0) := by
    have := ((tendsto_iff_norm_sub_tendsto_zero).mp hG).pow 2
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun j => ?_) hbound
  exact (source_l2BoundedMartingale_inner_self_eq_zero_iff ℱ
    (source_l2BoundedMartingale_sub ℱ (hH j) hMH)).1

end ProSto.Martingales
