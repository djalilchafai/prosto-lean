import ProSto.Martingales.SourcePositiveSupermartingaleEnergyCore
import ProSto.Martingales.SourceSubmartingaleL1Bounded
import ProSto.Martingales.DoobPositiveSourceFatou
import ProSto.Martingales.L2BoundedSourceTheorem
import ProSto.Martingales.DoobPositiveSupermartingaleOrdinaryFatou
import ProSto.Martingales.DoobBracketCompensatedSquareMartingale
import ProSto.Martingales.DoobBracketMonotone
import ProSto.Conditioning.SourcePositiveConditionalFatou
import ProSto.Conditioning.SourceConditionalPropertyIdentification

/-!
# Proof of `doobsurmartpos`: energy, `R → ∞`, convergence and Fatou steps

Source: `ch-martingales.tex`, proof of theorem `doobsurmartpos`,
lines 1764–1825 (including the footnotes of lines 1779–1798).
Same conventions as `SourcePositiveSupermartingaleProofDecomposition`:
`Y = f(X)`, `M`, `A` the canonical Doob decomposition of `Y`,
`T_R = doobPositiveDriftTruncationTime A R`.
-/

open Filter MeasureTheory
open scoped Topology ProbabilityTheory ENNReal NNReal BigOperators

namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Lines 1764–1777.  For every `R ≥ 0` and `n`:
`E(∑_{k<n} (ΔM^T_k)²) ≤ E(Y_{n∧T}²) ≤ 1`, and by orthogonality of
square-integrable martingale increments (`M₀ = 0`)
`E(M_{n∧T}²) = E(∑_{k<n} (ΔM^T_k)²) ≤ 1`; the bound does not depend on `R`. -/
theorem source_psm_stopped_energy
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ) (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n)
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hStrict : StrictAnti (fun x : ℝ≥0 => (f x).val))
    (hConvex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal f))
    (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    let Y : ℕ → Ω → ℝ := fun n ω => doobPositiveTransformReal f (X n ω)
    let A := doobExistencePredictablePart ℱ μ Y
    let M := doobExistenceMartingalePart ℱ μ Y
    let T := doobPositiveDriftTruncationTime A R
    let Mstop : ℕ → Ω → ℝ := fun j ω => doobPositiveMartingaleStoppedAt M T j ω
    let Ystop : ℕ → Ω → ℝ := fun j ω => Y (min j (WithTop.untopD j (T ω))) ω
    ∫ ω, ∑ k ∈ Finset.range n, (Mstop (k + 1) ω - Mstop k ω) ^ 2 ∂μ ≤
        ∫ ω, (Ystop n ω) ^ 2 ∂μ ∧
      ∫ ω, (Ystop n ω) ^ 2 ∂μ ≤ 1 ∧
      ∫ ω, (Mstop n ω) ^ 2 ∂μ =
        ∫ ω, ∑ k ∈ Finset.range n, (Mstop (k + 1) ω - Mstop k ω) ^ 2 ∂μ ∧
      ∫ ω, (Mstop n ω) ^ 2 ∂μ ≤ 1 := by
  intro Y A M T Mstop Ystop
  obtain ⟨hDecomp, _, hA0, hMmart, hApred, hAmono, _⟩ :=
    source_psm_doob_decomposition ℱ X hX hXpositive f hStrict hConvex
  have hYad : ∀ k, StronglyMeasurable[ℱ k] (Y k) :=
    (doobPositiveTransform_of_positive_supermartingale ℱ X hX hXpositive f hStrict
      hConvex).1.stronglyAdapted
  have hYr : ∀ k, 0 ≤ᵐ[μ] Y k ∧ Y k ≤ᵐ[μ] 1 := fun k =>
    ⟨Eventually.of_forall fun ω => (doobPositiveTransform_range f (X k ω)).1.le,
      Eventually.of_forall fun ω => (doobPositiveTransform_range f (X k ω)).2⟩
  obtain ⟨h1, h2, h3⟩ := source_psm_stopped_energy_core ℱ Y M A R n hR hMmart hApred hDecomp
    hYad (fun ω => congrFun hA0 ω) hAmono hYr
  exact ⟨h1, h2, h3, by rw [h3]; exact h1.trans h2⟩

/-- Footnote, lines 1779–1784: for a real sequence `a` and
`t_R = inf {n : a_n > R}`, `t_R → +∞` as `R → +∞`; if `a` is bounded above,
`t_R = +∞` for `R > sup a`. -/
theorem source_threshold_sequence_footnote (a : ℕ → ℝ) :
    let t : ℝ → WithTop ℕ := fun R => by
      classical
      exact if h : ∃ n, R < a n then (Nat.find h : WithTop ℕ) else ⊤
    (∀ N : ℕ, ∀ᶠ R in atTop, (N : WithTop ℕ) < t R) ∧
      (BddAbove (Set.range a) → ∀ R, sSup (Set.range a) < R → t R = ⊤) := by
  intro t
  classical
  refine ⟨fun N => ?_, fun hB R hR => ?_⟩
  · filter_upwards [eventually_ge_atTop ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ a)]
      with R hR
    simp only [t]
    split_ifs with h
    · have hlt : N < Nat.find h := by
        by_contra hle
        have := Nat.find_spec h
        have hmem : Nat.find h ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        have := Finset.le_sup' a hmem
        linarith
      exact_mod_cast hlt
    · exact WithTop.coe_lt_top N
  · simp only [t]
    rw [dite_eq_right]
    rintro ⟨n, hn⟩
    have := le_csSup hB ⟨n, rfl⟩
    linarith

/-- Line 1781: `T_R → +∞` as `R → +∞`, for every `ω` (the `Aₙ` are finite). -/
theorem source_psm_truncation_tends_to_infinity (A : ℕ → Ω → ℝ) (ω : Ω) :
    ∀ N : ℕ, ∀ᶠ R in atTop, (N : WithTop ℕ) < doobPositiveDriftTruncationTime A R ω := by
  intro N
  filter_upwards [eventually_ge_atTop
    ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun k => A (k + 1) ω))] with R hR
  rw [← not_le, doobPositiveDriftTruncationTime_le_iff]
  rintro ⟨k, hk, hlt⟩
  have := Finset.le_sup' (fun k => A (k + 1) ω) hk
  linarith

/-- Lines 1785–1804: at fixed `n`, `M_{n∧T_R} = Mₙ` eventually as `R → ∞`,
and Fatou's lemma gives `E(Mₙ²) ≤ liminf_{R→∞} E(M_{n∧T_R}²) ≤ 1`. -/
theorem source_psm_fatou_in_R
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ) (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n)
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hStrict : StrictAnti (fun x : ℝ≥0 => (f x).val))
    (hConvex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal f)) (n : ℕ) :
    let Y : ℕ → Ω → ℝ := fun n ω => doobPositiveTransformReal f (X n ω)
    let A := doobExistencePredictablePart ℱ μ Y
    let M := doobExistenceMartingalePart ℱ μ Y
    (∀ ω, ∀ᶠ R in atTop,
      doobPositiveMartingaleStoppedAt M (doobPositiveDriftTruncationTime A R) n ω = M n ω) ∧
    (∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) ≤
      liminf (fun R : ℝ => ∫⁻ ω, ENNReal.ofReal
        (doobPositiveMartingaleStoppedAt M (doobPositiveDriftTruncationTime A R) n ω ^ 2) ∂μ)
        atTop ∧
    liminf (fun R : ℝ => ∫⁻ ω, ENNReal.ofReal
        (doobPositiveMartingaleStoppedAt M (doobPositiveDriftTruncationTime A R) n ω ^ 2) ∂μ)
        atTop ≤ 1 ∧
    ∫ ω, M n ω ^ 2 ∂μ ≤ 1 := by
  intro Y A M
  have hEv : ∀ ω, ∀ᶠ R in atTop,
      doobPositiveMartingaleStoppedAt M (doobPositiveDriftTruncationTime A R) n ω = M n ω := by
    intro ω
    filter_upwards [source_psm_truncation_tends_to_infinity A ω n] with R hR
    simp only [doobPositiveMartingaleStoppedAt]
    congr 1
    cases hT : doobPositiveDriftTruncationTime A R ω with
    | top => simp
    | coe t =>
      rw [hT] at hR
      have : n < t := WithTop.coe_lt_coe.mp hR
      show min n t = n
      exact Nat.min_eq_left this.le
  have hMeas (R : ℝ) : Measurable fun ω => ENNReal.ofReal
      (doobPositiveMartingaleStoppedAt M (doobPositiveDriftTruncationTime A R) n ω ^ 2) := by
    obtain ⟨_, _, _, _, hMart, _⟩ :=
      source_psm_truncation ℱ X hX hXpositive f hStrict hConvex (max R 0) (le_max_right _ _)
    have hm := (doobPositiveDriftStoppedMartingale ℱ M A
      (source_psm_doob_decomposition ℱ X hX hXpositive f hStrict hConvex).2.2.2.1 R
      (source_psm_doob_decomposition ℱ X hX hXpositive f hStrict hConvex).2.2.2.2.1)
    exact ENNReal.measurable_ofReal.comp
      (((hm.stronglyMeasurable n).mono (ℱ.le n)).measurable.pow_const 2)
  have hLim : (fun ω => ENNReal.ofReal (M n ω ^ 2)) = fun ω => liminf (fun R : ℝ =>
      ENNReal.ofReal (doobPositiveMartingaleStoppedAt M
        (doobPositiveDriftTruncationTime A R) n ω ^ 2)) atTop := by
    funext ω
    refine (Tendsto.liminf_eq ?_).symm
    exact tendsto_const_nhds.congr' ((hEv ω).mono fun R h => by dsimp only; rw [h])
  have hFatou := lintegral_liminf_le (μ := μ) (u := (atTop : Filter ℝ)) hMeas
  rw [← hLim] at hFatou
  have hEach : ∀ᶠ R in (atTop : Filter ℝ), (∫⁻ ω, ENNReal.ofReal
      (doobPositiveMartingaleStoppedAt M (doobPositiveDriftTruncationTime A R) n ω ^ 2) ∂μ)
        ≤ 1 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    obtain ⟨_, _, _, h4⟩ := source_psm_stopped_energy ℱ X hX hXpositive f hStrict hConvex R hR n
    obtain ⟨_, _, _, _, _, hL2⟩ := source_psm_truncation ℱ X hX hXpositive f hStrict hConvex R hR
    rw [← ofReal_integral_eq_lintegral_ofReal ((hL2 n).integrable_sq)
      (Eventually.of_forall fun ω => sq_nonneg _)]
    simpa using ENNReal.ofReal_le_ofReal h4
  have hLe : liminf (fun R : ℝ => ∫⁻ ω, ENNReal.ofReal
      (doobPositiveMartingaleStoppedAt M (doobPositiveDriftTruncationTime A R) n ω ^ 2) ∂μ)
        atTop ≤ 1 := liminf_le_of_frequently_le' hEach.frequently
  refine ⟨hEv, hFatou, hLe, ?_⟩
  exact doobPositiveSource_secondMoment_le_one ℱ X hX hXpositive f hStrict hConvex n

/-- Footnote, lines 1785–1797 (Meyer): for a square-integrable martingale and
`T = inf {n : ⟨M⟩_{n+1} > R}`, `M² - M₀² - ⟨M⟩` is a martingale (Doob
decomposition of `M²`) and `E(M_{n∧T}²) = E(M₀²) + E(⟨M⟩_{n∧T}) ≤ E(M₀²) + R`;
so `M^T` is a martingale bounded in `L²`. -/
theorem source_bracket_truncation_footnote
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) (R : ℝ) (hR : 0 ≤ R) :
    let B := obliqueBracket ℱ μ M
    let T := doobPositiveDriftTruncationTime B R
    Martingale (obliqueBracketCompensatedSquare ℱ μ M) ℱ μ ∧
    IsStoppingTime ℱ T ∧
    Martingale (fun n ω => doobPositiveMartingaleStoppedAt M T n ω) ℱ μ ∧
    (∀ n, ∫ ω, doobPositiveMartingaleStoppedAt M T n ω ^ 2 ∂μ =
      ∫ ω, M 0 ω ^ 2 ∂μ + ∫ ω, doobPositiveDriftStoppedAt B T n ω ∂μ) ∧
    (∀ n, ∫ ω, doobPositiveMartingaleStoppedAt M T n ω ^ 2 ∂μ ≤ ∫ ω, M 0 ω ^ 2 ∂μ + R) := by
  intro B T
  classical
  have hN := martingale_obliqueBracketCompensatedSquare ℱ M hM hL2
  have hB0 : ∀ ω, B 0 ω = 0 := fun ω => by simp [B, obliqueBracket]
  have hBpred : ∀ n, StronglyMeasurable[ℱ n] (B (n + 1)) := by
    intro n
    simp only [B, obliqueBracket]
    refine Finset.stronglyMeasurable_sum _ fun k hk => ?_
    exact stronglyMeasurable_condExp.mono (ℱ.mono (by
      have := Finset.mem_range.mp hk; omega))
  have hT : IsStoppingTime ℱ T := doobPositiveDriftTruncationTime_isStoppingTime ℱ B R hBpred
  have hMT : Martingale (fun n ω => doobPositiveMartingaleStoppedAt M T n ω) ℱ μ :=
    doobPositiveDriftStoppedMartingale ℱ M B hM R hBpred
  have hNT : Martingale (fun n ω => doobPositiveMartingaleStoppedAt
      (obliqueBracketCompensatedSquare ℱ μ M) T n ω) ℱ μ :=
    doobPositiveDriftStoppedMartingale ℱ _ B hN R hBpred
  have hMTL2 (n : ℕ) : MemLp (fun ω => doobPositiveMartingaleStoppedAt M T n ω) 2 μ := by
    have h := memLp_stoppedProcess hT hL2 n
    rw [source_psm_stoppedProcess_eq M T n] at h
    exact h
  have hId (n : ℕ) : (fun ω => doobPositiveDriftStoppedAt B T n ω) =
      fun ω => doobPositiveMartingaleStoppedAt M T n ω ^ 2 - M 0 ω ^ 2 -
        doobPositiveMartingaleStoppedAt (obliqueBracketCompensatedSquare ℱ μ M) T n ω := by
    funext ω
    simp only [doobPositiveDriftStoppedAt, doobPositiveMartingaleStoppedAt,
      obliqueBracketCompensatedSquare]
    ring
  have hNexp (n : ℕ) : ∫ ω, doobPositiveMartingaleStoppedAt
      (obliqueBracketCompensatedSquare ℱ μ M) T n ω ∂μ = 0 := by
    calc _ = ∫ ω, μ[fun ω => doobPositiveMartingaleStoppedAt
            (obliqueBracketCompensatedSquare ℱ μ M) T n ω | ℱ 0] ω ∂μ :=
          (integral_condExp (ℱ.le 0)).symm
      _ = ∫ ω, doobPositiveMartingaleStoppedAt
            (obliqueBracketCompensatedSquare ℱ μ M) T 0 ω ∂μ :=
          integral_congr_ae (hNT.condExp_ae_eq (Nat.zero_le n))
      _ = 0 := by
          apply integral_eq_zero_of_ae
          refine Eventually.of_forall fun ω => ?_
          simp [doobPositiveMartingaleStoppedAt, obliqueBracketCompensatedSquare, hB0, B]
  have hEq (n : ℕ) : ∫ ω, doobPositiveMartingaleStoppedAt M T n ω ^ 2 ∂μ =
      ∫ ω, M 0 ω ^ 2 ∂μ + ∫ ω, doobPositiveDriftStoppedAt B T n ω ∂μ := by
    have i1 : Integrable (fun ω => doobPositiveMartingaleStoppedAt M T n ω ^ 2) μ :=
      (hMTL2 n).integrable_sq
    have i2 : Integrable (fun ω => M 0 ω ^ 2) μ := (hL2 0).integrable_sq
    have i3 : Integrable (fun ω => doobPositiveMartingaleStoppedAt
        (obliqueBracketCompensatedSquare ℱ μ M) T n ω) μ := hNT.integrable n
    have i12 : Integrable (fun ω => doobPositiveMartingaleStoppedAt M T n ω ^ 2 -
        M 0 ω ^ 2) μ := i1.sub i2
    rw [hId n, integral_sub i12 i3, integral_sub i1 i2, hNexp n]
    ring
  refine ⟨hN, hT, hMT, hEq, fun n => ?_⟩
  rw [hEq n]
  have hle : ∫ ω, doobPositiveDriftStoppedAt B T n ω ∂μ ≤ ∫ ω, R ∂μ := by
    have i1 := (hMTL2 n).integrable_sq
    have i2 := (hL2 0).integrable_sq
    have i3 := hNT.integrable n
    have hint : Integrable (fun ω => doobPositiveDriftStoppedAt B T n ω) μ := by
      rw [hId n]; exact (i1.sub i2).sub i3
    exact integral_mono hint (integrable_const R)
      (fun ω => doobPositiveDriftStoppedAt_le B R hR hB0 n ω)
  simp at hle
  linarith

/-- Lines 1805–1811.  `M` is bounded in `L²` (`E(Mₙ²) ≤ 1`), so by `martborL2`
it converges a.s. and in `L²` to `M∞ ∈ L²`; hence `Yₙ → Y∞ = Y₀ + M∞ + A∞ ∈ [0,1]`
a.s.; with `X∞ = f⁻¹(Y∞)` and the convention `f⁻¹(0) = +∞`,
`Xₙ → X∞` a.s. in `[0,+∞]`. -/
theorem source_psm_convergence_identification
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ) (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n)
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hStrict : StrictAnti (fun x : ℝ≥0 => (f x).val))
    (hConvex : ConvexOn ℝ (Set.Ici (0 : ℝ)) (doobPositiveTransformReal f)) :
    let Y : ℕ → Ω → ℝ := fun n ω => doobPositiveTransformReal f (X n ω)
    let A := doobExistencePredictablePart ℱ μ Y
    let M := doobExistenceMartingalePart ℱ μ Y
    ∃ Minf : Ω → ℝ, MemLp Minf 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (Minf ω))) ∧
      Tendsto (fun n => eLpNorm (M n - Minf) 2 μ) atTop (𝓝 0) ∧
      let Yinf : Ω → ℝ := fun ω => Y 0 ω + Minf ω + (doobPositiveAInfinity A ω).toReal
      (∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Yinf ω))) ∧
      (∀ᵐ ω ∂μ, Yinf ω ∈ Set.Icc 0 1) ∧
      let Xinf := doobPositiveXInfinity Yinf (doobPositiveInverseReal f)
      (∀ ω, Yinf ω = 0 → Xinf ω = ∞) ∧
      (∀ ω, 0 < Yinf ω → Yinf ω ≤ 1 →
        Xinf ω = ENNReal.ofReal (doobPositiveInverseReal f (Yinf ω)) ∧
        doobPositiveTransformReal f (doobPositiveInverseReal f (Yinf ω)) = Yinf ω) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => ENNReal.ofReal (X n ω)) atTop (𝓝 (Xinf ω))) := by
  intro Y A M
  obtain ⟨hDecomp, _, _, hMmart, _, _, _, _, _, hAlim, _⟩ :=
    source_psm_doob_decomposition ℱ X hX hXpositive f hStrict hConvex
  have hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.one_lt_top)
    obtain ⟨hL2, hle⟩ := doobPositiveSource_secondMoment_and_memLp_two ℱ X hX hXpositive f
      hStrict hConvex n
    rw [← ofReal_integral_eq_lintegral_ofReal (hL2.integrable_sq)
      (Eventually.of_forall fun ω => sq_nonneg _)]
    simpa using ENNReal.ofReal_le_ofReal hle
  obtain ⟨L, hL, hAE, hL2conv, _⟩ := l2Bounded_martingale_full_source_theorem ℱ M hMmart hBound
  refine ⟨L, hL, hAE, hL2conv, ?_⟩
  intro Yinf
  have hYconv : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Yinf ω)) := by
    filter_upwards [hAE, hAlim] with ω hM hA
    have h := (tendsto_const_nhds (x := Y 0 ω)).add hM |>.add hA
    refine h.congr fun n => ?_
    exact (hDecomp n ω).symm
  have hRange (n : ℕ) (ω : Ω) : 0 < Y n ω ∧ Y n ω ≤ 1 := doobPositiveTransform_range f (X n ω)
  have hYinfR : ∀ᵐ ω ∂μ, Yinf ω ∈ Set.Icc 0 1 := by
    filter_upwards [hYconv] with ω hω
    exact isClosed_Icc.mem_of_tendsto hω (Eventually.of_forall fun n =>
      ⟨(hRange n ω).1.le, (hRange n ω).2⟩)
  refine ⟨hYconv, hYinfR, ?_⟩
  intro Xinf
  have hC := doobPositiveInverseReal_contracts f
  have hSA := doobPositiveTransformReal_strictAnti f hStrict
  refine ⟨fun ω h => by simp [Xinf, doobPositiveXInfinity, h], fun ω h0 h1 => ⟨?_, hC.2.1 _ h0 h1⟩, ?_⟩
  · simp [Xinf, doobPositiveXInfinity, h0.ne']
  · have hT := doobPositive_inverse_transform_tendsto (μ := μ) Y Yinf (doobPositiveInverseReal f)
      (fun n ω => (hRange n ω).1) (fun n ω => (hRange n ω).2) hYconv hYinfR
      (fun y hy => continuousWithinAt_inverse_of_strictAnti _ _ hSA hC.1 hC.2.1 hy)
      (tendsto_inverse_at_zero_of_strictAnti _ _ hSA
        (fun x hx => (doobPositiveTransform_range f x).1)
        (fun x hx => (doobPositiveTransform_range f x).2) hC.1 hC.2.1)
    filter_upwards [hT, ae_all_iff.mpr hXpositive] with ω hω hpos
    refine hω.congr fun n => ?_
    simp only [Y]
    rw [hC.2.2 _ (hpos n)]

/-- Lines 1812–1817: Fatou's lemma, `E(X∞) ≤ liminf E(Xₙ) ≤ E(X₀) < ∞`, so `X∞`
is finite a.s. and belongs to `L¹` (for the a.s. limit `X∞ ∈ [0,∞]` of `Xₙ`). -/
theorem source_psm_limit_fatou
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ) (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n)
    (Xinf : Ω → ℝ≥0∞)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => ENNReal.ofReal (X n ω)) atTop (𝓝 (Xinf ω))) :
    (∫⁻ ω, Xinf ω ∂μ) ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω) ∂μ) atTop ∧
      liminf (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω) ∂μ) atTop ≤
        ENNReal.ofReal (∫ ω, X 0 ω ∂μ) ∧
      ENNReal.ofReal (∫ ω, X 0 ω ∂μ) < ∞ ∧
      (∀ᵐ ω ∂μ, Xinf ω < ∞) ∧ Integrable (fun ω => (Xinf ω).toReal) μ := by
  have hMeas (n : ℕ) : Measurable fun ω => ENNReal.ofReal (X n ω) :=
    ENNReal.measurable_ofReal.comp ((hX.stronglyMeasurable n).mono (ℱ.le n)).measurable
  have hEq : Xinf =ᵐ[μ] fun ω => liminf (fun n => ENNReal.ofReal (X n ω)) atTop := by
    filter_upwards [hlim] with ω hω
    exact hω.liminf_eq.symm
  have h1 : (∫⁻ ω, Xinf ω ∂μ) ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω) ∂μ) atTop := by
    rw [lintegral_congr_ae hEq]
    exact lintegral_liminf_le hMeas
  have hEach (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (X n ω) ∂μ ≤ ENNReal.ofReal (∫ ω, X 0 ω ∂μ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hX.integrable n) (hXpositive n)]
    exact ENNReal.ofReal_le_ofReal (by
      simpa using hX.setIntegral_le (Nat.zero_le n) MeasurableSet.univ)
  have h2 : liminf (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω) ∂μ) atTop ≤
      ENNReal.ofReal (∫ ω, X 0 ω ∂μ) :=
    liminf_le_of_frequently_le' (Frequently.of_forall hEach)
  obtain ⟨hInt, _, hfin⟩ := doobPositiveSupermartingale_ordinaryFatou ℱ X Xinf hX hXpositive hlim
  exact ⟨h1, h2, ENNReal.ofReal_lt_top, hfin, hInt⟩

/-- Lines 1819–1825: for `m ≥ n`, `E(Xₘ | ℱₙ) ≤ Xₙ`; conditional Fatou gives
`E(X∞ | ℱₙ) ≤ liminf_m E(Xₘ | ℱₙ) ≤ Xₙ` a.s. (stated in `[0,∞]`); and since
`Xₙ → X∞` a.s., `L¹` convergence holds iff `(Xₙ)` is u.i. (general fact). -/
theorem source_psm_conditional_fatou
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ) (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n)
    (Xinf : Ω → ℝ) (hXinf : Integrable Xinf μ) (hXinf0 : 0 ≤ᵐ[μ] Xinf)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Xinf ω))) :
    (∀ n m, n ≤ m → μ[X m | ℱ n] ≤ᵐ[μ] X n) ∧
    (∀ n, ∀ᵐ ω ∂μ, ENNReal.ofReal (μ[Xinf | ℱ n] ω) ≤
      liminf (fun m => ENNReal.ofReal (μ[X m | ℱ n] ω)) atTop) ∧
    (∀ n, ∀ᵐ ω ∂μ, liminf (fun m => ENNReal.ofReal (μ[X m | ℱ n] ω)) atTop ≤
      ENNReal.ofReal (X n ω)) ∧
    (∀ n, μ[Xinf | ℱ n] ≤ᵐ[μ] X n) ∧
    (Tendsto (fun n => eLpNorm (X n - Xinf) 1 μ) atTop (𝓝 0) ↔ UniformIntegrable X 1 μ) := by
  have hSup (n m : ℕ) (h : n ≤ m) : μ[X m | ℱ n] ≤ᵐ[μ] X n := hX.2.1 n m h
  have hMeas (m : ℕ) : Measurable fun ω => ENNReal.ofReal (X m ω) :=
    ENNReal.measurable_ofReal.comp ((hX.stronglyMeasurable m).mono (ℱ.le m)).measurable
  have hFatou (n : ℕ) : ∀ᵐ ω ∂μ, ENNReal.ofReal (μ[Xinf | ℱ n] ω) ≤
      liminf (fun m => ENNReal.ofReal (μ[X m | ℱ n] ω)) atTop := by
    have hF := ProSto.Conditioning.sourcePositiveCandidate_fatou μ (ℱ n) (ℱ.le n)
      (fun m ω => ENNReal.ofReal (X m ω)) hMeas
    have hL := ProSto.Conditioning.sourcePositiveCandidate_ae_eq_condLExp μ (ℱ n) (ℱ.le n)
      (fun ω => liminf (fun m => ENNReal.ofReal (X m ω)) atTop) (Measurable.liminf hMeas)
    have hLiminf : (fun ω => liminf (fun m => ENNReal.ofReal (X m ω)) atTop) =ᵐ[μ]
        fun ω => ENNReal.ofReal (Xinf ω) := by
      filter_upwards [hlim] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq
    have hL2 := condLExp_congr_ae (mΩ := ℱ n) hLiminf
    have hL3 := condLExp_ofReal (ℱ n) hXinf hXinf0
    have hEach : ∀ᵐ ω ∂μ, ∀ m, ProSto.Conditioning.sourcePositiveConditionalCandidate μ (ℱ n)
        (ℱ.le n) (fun ω => ENNReal.ofReal (X m ω)) (hMeas m) ω =
          ENNReal.ofReal (μ[X m | ℱ n] ω) := by
      refine ae_all_iff.mpr fun m => ?_
      have a1 := ProSto.Conditioning.sourcePositiveCandidate_ae_eq_condLExp μ (ℱ n) (ℱ.le n)
        (fun ω => ENNReal.ofReal (X m ω)) (hMeas m)
      have a2 := condLExp_ofReal (ℱ n) (hX.integrable m) (hXpositive m)
      filter_upwards [a1, a2] with ω h1 h2
      rw [h1, h2]
    filter_upwards [hF, hL, hL2, hL3, hEach] with ω hf hl hl2 hl3 he
    rw [← hl3, ← hl2, ← hl]
    refine hf.trans (le_of_eq ?_)
    congr 1
    funext m
    exact he m
  have hUpper (n : ℕ) : ∀ᵐ ω ∂μ, liminf (fun m => ENNReal.ofReal (μ[X m | ℱ n] ω)) atTop ≤
      ENNReal.ofReal (X n ω) := by
    have hall : ∀ᵐ ω ∂μ, ∀ m, n ≤ m → μ[X m | ℱ n] ω ≤ X n ω :=
      ae_all_iff.mpr fun m => by
        by_cases h : n ≤ m
        · filter_upwards [hSup n m h] with ω hω _ using hω
        · exact Eventually.of_forall fun ω h' => absurd h' h
    filter_upwards [hall] with ω hω
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact ENNReal.ofReal_le_ofReal (hω m hm)
  refine ⟨hSup, hFatou, hUpper,
    fun n => supermartingale_condExp_limit_ae_le ℱ X Xinf hX hXpositive hXinf hXinf0 hlim n,
    source_L1_convergence_iff_UI_general X Xinf hX.integrable hXinf hlim⟩

end ProSto.Martingales
