import ProSto.Martingales.MartingaleCltFullSourceTheorem
import ProSto.Martingales.L2BoundedSourceTheorem
import ProSto.Martingales.DoobBracketL2BoundedEquivalence
import ProSto.Basics.SourceSlutskyCorollaries

/-! ch-martingales.tex lines 2683–2735: the introduction of the martingale CLT
section, Theorem `tlcmart`, and the remarks on the self-normalised CLT (via
Slutsky) and the weak law of large numbers.

Bracket: `obliqueBracket ℱ P M n = Σ_{k<n} E((M_{k+1}-M_k)² | F_k)`, i.e. the source
`⟨M⟩_n = Σ_{k=1}^n E(Δ_k² | F_{k-1})`. The generic lemmas below are stated for an
arbitrary measurable nonnegative-or-not process `B` with `B_n/σ_n² → 1` in
probability; they are then applied to `B = ⟨M⟩`. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Introduction (lines 2683–2691) -/

/-- Lines 2683–2691: for a square-integrable martingale, being bounded in `L²` is
equivalent to `⟨M⟩_∞ ∈ L¹`, and then (theorem `martborL2`) `M_n → M_∞` a.s. and
`M_n/√⟨M⟩_n → M_∞/√⟨M⟩_∞` a.s. on the event `{⟨M⟩_∞ > 0}` (where `⟨M⟩_∞ < ∞` a.s.). -/
theorem source_l2bounded_selfnormalized_limit
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) :
    (UniformSecondMomentBound μ M ↔ ENNRealMemL1 μ (obliqueBracketInfinity (μ := μ) ℱ M)) ∧
    (UniformSecondMomentBound μ M →
      ∃ L : Ω → ℝ, MemLp L 2 μ ∧ (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
        ∀ᵐ ω ∂μ, 0 < obliqueBracketInfinity (μ := μ) ℱ M ω →
          obliqueBracketInfinity (μ := μ) ℱ M ω < ∞ ∧
          Tendsto (fun n => M n ω / Real.sqrt (obliqueBracket ℱ μ M n ω)) atTop
            (𝓝 (L ω / Real.sqrt (obliqueBracketInfinity (μ := μ) ℱ M ω).toReal))) := by
  have hEq := martingaleL2Bounded_iff_obliqueBracketInfinity_memL1 ℱ M hM hL2
  refine ⟨hEq, fun hU => ?_⟩
  have hBound := (secondMomentSup_lt_top_iff_uniformBound M hL2).mpr hU
  obtain ⟨L, hL, hAE, -⟩ := l2Bounded_martingale_full_source_theorem ℱ M hM hBound
  refine ⟨L, hL, hAE, ?_⟩
  have hfin := (hEq.mp hU).1
  filter_upwards [hAE, obliqueBracketENNReal_tendsto_infinity_ae (μ := μ) ℱ M, hfin,
    obliqueBracket_increasing_and_nonneg_ae (μ := μ) ℱ M] with ω hω hB hBf hnn hpos
  refine ⟨lt_top_iff_ne_top.mpr hBf, ?_⟩
  have hBr : Tendsto (fun n => obliqueBracket ℱ μ M n ω) atTop
      (𝓝 (obliqueBracketInfinity (μ := μ) ℱ M ω).toReal) := by
    have h := (ENNReal.tendsto_toReal hBf).comp hB
    refine h.congr fun n => ?_
    simp [Function.comp_apply, ENNReal.toReal_ofReal (hnn.2 n)]
  have hpos' : 0 < (obliqueBracketInfinity (μ := μ) ℱ M ω).toReal :=
    ENNReal.toReal_pos hpos.ne' hBf
  exact hω.div (Real.continuous_sqrt.continuousAt.tendsto.comp hBr)
    (Real.sqrt_pos.mpr hpos').ne'

/-! ### Theorem `tlcmart` (lines 2694–2708) -/

/-- Theorem `tlcmart` (lines 2694–2708): for a square-integrable martingale and a
deterministic `0 < σ_n → ∞` such that (i) `⟨M⟩_n/σ_n² → 1` in probability and
(ii) the conditional Lindeberg condition
`σ_n⁻² Σ_{k=1}^n E(|Δ_k|² 1{|Δ_k| > εσ_n} | F_{k-1}) → 0` in probability for every
`ε > 0`, one has `M_n/σ_n → N(0,1)` in law. -/
theorem source_tlcmart (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P)
    (hL2 : ∀ k, MemLp (M k) 2 P) (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n)
    (hσ : Tendsto σ atTop atTop)
    (hV : TendstoInMeasure P (fun n ω => obliqueBracket ℱ P M n ω / (σ n)^2) atTop (fun _ => 1))
    (hL : ∀ ε : ℝ, 0 < ε → TendstoInMeasure P
      (fun n ω => (∑ k ∈ Finset.range n,
        P[(fun z => if ε * σ n < |M (k+1) z - M k z| then |M (k+1) z - M k z|^2 else 0) | ℱ k] ω)
          / (σ n)^2) atTop (0 : Ω → ℝ)) :
    TendstoInDistribution (fun n ω => M n ω / σ n) atTop id (fun _ => P) (gaussianReal 0 1) := by
  apply tlcmart_full_source_theorem P ℱ M hM hL2 σ hs hσ hV
  intro δ hδ
  have he : martingaleCltOriginalLindeberg P ℱ M σ δ = fun n ω => (∑ k ∈ Finset.range n,
      P[(fun z => if δ * σ n < |M (k+1) z - M k z| then |M (k+1) z - M k z|^2 else 0) | ℱ k] ω)
        / (σ n)^2 := by
    funext n ω
    simp only [martingaleCltOriginalLindeberg, martingaleCltTailSquare, sq_abs]
  rw [he]
  exact hL δ hδ

/-! ### Generic consequences of (i) -/

/-- The factor `σ_n/√B_n · 1{B_n > 0}`. -/
def sourceSigmaOverSqrt (σ : ℕ → ℝ) (B : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if 0 < B n ω then σ n / Real.sqrt (B n ω) else 0

/-- The self-normalised variable `M_n/√B_n · 1{B_n > 0}` (zero on `{B_n = 0}`). -/
def sourceSelfNormalized (M B : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if 0 < B n ω then M n ω / Real.sqrt (B n ω) else 0

/-- The bracket-normalised variable `M_n/B_n · 1{B_n > 0}` (zero on `{B_n = 0}`). -/
def sourceBracketNormalized (M B : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if 0 < B n ω then M n ω / B n ω else 0

theorem source_bracket_small_event (B : ℕ → Ω → ℝ) (σ : ℕ → ℝ)
    (n : ℕ) : {ω | B n ω ≤ 0} ⊆ {ω | 1/2 ≤ dist (B n ω / (σ n)^2) 1} := by
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h : B n ω / (σ n)^2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hω (sq_nonneg _)
  rw [Real.dist_eq]
  exact le_abs.mpr (Or.inr (by linarith))

/-- Lines 2723–2726: (i) gives `P(⟨M⟩_n = 0) ≤ P(|⟨M⟩_n/σ_n² - 1| ≥ 1/2) → 0`
(stated for the larger event `{B_n ≤ 0}`). -/
theorem source_bracket_zero_prob (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℕ → Ω → ℝ) (σ : ℕ → ℝ)
    (hV : TendstoInMeasure P (fun n ω => B n ω / (σ n)^2) atTop (fun _ => 1)) :
    (∀ n, P {ω | B n ω = 0} ≤ P {ω | 1/2 ≤ |B n ω / (σ n)^2 - 1|}) ∧
    Tendsto (fun n => P {ω | B n ω ≤ 0}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist] at hV
  refine ⟨fun n => measure_mono fun ω hω => ?_, ?_⟩
  · have h := source_bracket_small_event B σ n (show B n ω ≤ 0 from le_of_eq hω)
    simpa [Real.dist_eq] using h
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hV (1/2) (by norm_num))
      (fun _ => bot_le) (fun n => measure_mono (source_bracket_small_event B σ n))

theorem sourceSigmaOverSqrt_eq (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n) (B : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sourceSigmaOverSqrt σ B n ω =
      (fun v : ℝ => if 0 < v then (Real.sqrt v)⁻¹ else 0) (B n ω / (σ n)^2) := by
  have hσ2 : 0 < (σ n)^2 := pow_pos (hs n) 2
  simp only [sourceSigmaOverSqrt]
  by_cases h : 0 < B n ω
  · rw [ite_eq_left h, ite_eq_left (div_pos h hσ2), Real.sqrt_div h.le, Real.sqrt_sq (hs n).le, inv_div]
  · rw [ite_eq_right h, ite_eq_right]
    intro h'
    exact h ((div_pos_iff_of_pos_right hσ2).mp h')

/-- Lines 2726–2728: `σ_n/√⟨M⟩_n · 1{⟨M⟩_n > 0} → 1` in probability. -/
theorem source_sigmaOverSqrt_tendsto (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℕ → Ω → ℝ) (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n)
    (hV : TendstoInMeasure P (fun n ω => B n ω / (σ n)^2) atTop (fun _ => 1)) :
    TendstoInMeasure P (sourceSigmaOverSqrt σ B) atTop (fun _ => 1) := by
  let g : ℝ → ℝ := fun v => if 0 < v then (Real.sqrt v)⁻¹ else 0
  have hg : ContinuousAt g 1 := by
    have hc : ContinuousAt (fun v : ℝ => (Real.sqrt v)⁻¹) 1 :=
      Real.continuous_sqrt.continuousAt.inv₀ (by simp)
    apply hc.congr
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with v hv
    simp [g, ite_eq_left hv]
  have h := ProSto.Basics.source_tendstoInMeasure_comp_continuousAt
    (fun n ω => B n ω / (σ n)^2) 1 g hg hV
  have he : sourceSigmaOverSqrt σ B = fun n ω => g (B n ω / (σ n)^2) := by
    funext n ω; exact sourceSigmaOverSqrt_eq σ hs B n ω
  have h1 : g 1 = 1 := by simp [g]
  rw [he]
  rw [h1] at h
  exact h

theorem sourceSigmaOverSqrt_measurable (σ : ℕ → ℝ) (B : ℕ → Ω → ℝ)
    (hB : ∀ n, Measurable (B n)) (n : ℕ) : Measurable (sourceSigmaOverSqrt σ B n) :=
  Measurable.ite (measurableSet_lt measurable_const (hB n))
    (measurable_const.div (hB n).sqrt) measurable_const

theorem sourceSelfNormalized_eq (M B : ℕ → Ω → ℝ) (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n)
    (n : ℕ) (ω : Ω) :
    sourceSelfNormalized M B n ω = M n ω / σ n * sourceSigmaOverSqrt σ B n ω := by
  simp only [sourceSelfNormalized, sourceSigmaOverSqrt]
  by_cases h : 0 < B n ω
  · rw [ite_eq_left h, ite_eq_left h]
    have h1 := (hs n).ne'
    have h2 := (Real.sqrt_pos.mpr h).ne'
    field_simp
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Line 2718 (and 2719–2728): by Slutsky's lemma, under (i), `M_n/σ_n → N(0,1)` in
law if and only if the self-normalised `M_n/√⟨M⟩_n · 1{⟨M⟩_n>0} → N(0,1)` in law
(stated for an arbitrary measurable `B` with `B_n/σ_n² → 1` in probability). -/
theorem source_selfnormalized_iff (P : Measure Ω) [IsProbabilityMeasure P]
    (M B : ℕ → Ω → ℝ) (hMm : ∀ n, Measurable (M n)) (hBm : ∀ n, Measurable (B n))
    (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n)
    (hV : TendstoInMeasure P (fun n ω => B n ω / (σ n)^2) atTop (fun _ => 1)) :
    TendstoInDistribution (fun n ω => M n ω / σ n) atTop id (fun _ => P) (gaussianReal 0 1) ↔
      TendstoInDistribution (sourceSelfNormalized M B) atTop id (fun _ => P)
        (gaussianReal 0 1) := by
  have hR := source_sigmaOverSqrt_tendsto P B σ hs hV
  have hRm := sourceSigmaOverSqrt_measurable σ B hBm
  have hSNm (n : ℕ) : Measurable (sourceSelfNormalized M B n) :=
    Measurable.ite (measurableSet_lt measurable_const (hBm n))
      ((hMm n).div (hBm n).sqrt) measurable_const
  constructor
  · intro hC
    have h := hC.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) hR (fun n => (hRm n).aemeasurable)
    have e1 : (fun n ω => (fun p : ℝ × ℝ => p.1 * p.2) (M n ω / σ n, sourceSigmaOverSqrt σ B n ω))
        = sourceSelfNormalized M B := by
      funext n ω; exact (sourceSelfNormalized_eq M B σ hs n ω).symm
    have e2 : (fun ω : ℝ => (fun p : ℝ × ℝ => p.1 * p.2) (id ω, (1:ℝ))) = id := by
      funext ω; simp
    rw [e1, e2] at h
    exact h
  · intro hS
    let T : ℕ → Ω → ℝ := fun n ω => (fun v : ℝ => if 0 < v then Real.sqrt v else 0)
      (B n ω / (σ n)^2)
    have hT : TendstoInMeasure P T atTop (fun _ => 1) := by
      have hg : ContinuousAt (fun v : ℝ => if 0 < v then Real.sqrt v else 0) 1 := by
        apply Real.continuous_sqrt.continuousAt.congr
        filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with v hv
        simp [ite_eq_left hv]
      have h := ProSto.Basics.source_tendstoInMeasure_comp_continuousAt
        (fun n ω => B n ω / (σ n)^2) 1 _ hg hV
      simpa using h
    have hTm (n : ℕ) : Measurable (T n) :=
      Measurable.ite (measurableSet_lt measurable_const ((hBm n).div_const _))
        ((hBm n).div_const _).sqrt measurable_const
    have h := hS.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) hT (fun n => (hTm n).aemeasurable)
    have e2 : (fun ω : ℝ => (fun p : ℝ × ℝ => p.1 * p.2) (id ω, (1:ℝ))) = id := by
      funext ω; simp
    rw [e2] at h
    apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ h _
      (fun n => ((hMm n).div_const _).aemeasurable)
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (source_bracket_zero_prob P B σ hV).2 (fun _ => bot_le) (fun n => measure_mono ?_)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hpos
    push Not at hpos
    apply absurd hω
    rw [not_le]
    have hσ2 : 0 < (σ n)^2 := pow_pos (hs n) 2
    have hv : 0 < B n ω / (σ n)^2 := div_pos hpos hσ2
    have hsq : Real.sqrt (B n ω / (σ n)^2) = Real.sqrt (B n ω) / σ n := by
      rw [Real.sqrt_div hpos.le, Real.sqrt_sq (hs n).le]
    have h1 := (hs n).ne'
    have h2 := (Real.sqrt_pos.mpr hpos).ne'
    have hz : M n ω / σ n - sourceSelfNormalized M B n ω *
        (if 0 < B n ω / (σ n)^2 then Real.sqrt (B n ω / (σ n)^2) else 0) = 0 := by
      rw [ite_eq_left hv, hsq]
      simp only [sourceSelfNormalized, ite_eq_left hpos]
      field_simp
      ring
    simp only [Pi.sub_apply, Pi.zero_apply, Real.dist_eq, T]
    rw [hz]
    simpa using hε

/-- Lines 2718–2728 (refined target `selfnormalized-martingale-CLT`): under the
hypotheses of `tlcmart`, `M_n/√⟨M⟩_n · 1{⟨M⟩_n > 0} → N(0,1)` in law, with the
convention that the variable is zero on `{⟨M⟩_n = 0}`. -/
theorem source_selfnormalized_martingale_clt (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P)
    (hL2 : ∀ k, MemLp (M k) 2 P) (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n)
    (hσ : Tendsto σ atTop atTop)
    (hV : TendstoInMeasure P (fun n ω => obliqueBracket ℱ P M n ω / (σ n)^2) atTop (fun _ => 1))
    (hL : ∀ ε : ℝ, 0 < ε → TendstoInMeasure P
      (martingaleCltOriginalLindeberg P ℱ M σ ε) atTop (0 : Ω → ℝ)) :
    TendstoInDistribution (sourceSelfNormalized M (obliqueBracket ℱ P M)) atTop id
      (fun _ => P) (gaussianReal 0 1) :=
  (source_selfnormalized_iff P M (obliqueBracket ℱ P M)
    (fun n => ((hM.stronglyMeasurable n).mono (ℱ.le n)).measurable)
    (fun n => measurable_obliqueBracket ℱ M n) σ hs hV).mp
    (tlcmart_full_source_theorem P ℱ M hM hL2 σ hs hσ hV hL)

/-- Line 2729: by (i), `⟨M⟩_n → ∞` in probability: `P(⟨M⟩_n ≤ C) → 0` for every `C`. -/
theorem source_bracket_tendsto_infty_prob (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℕ → Ω → ℝ) (σ : ℕ → ℝ) (hσ : Tendsto σ atTop atTop)
    (hV : TendstoInMeasure P (fun n ω => B n ω / (σ n)^2) atTop (fun _ => 1)) (C : ℝ) :
    Tendsto (fun n => P {ω | B n ω ≤ C}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist] at hV
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hV (1/2) (by norm_num))
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hσ.eventually_ge_atTop (2*|C|+1)] with n hn
  apply measure_mono
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hσpos : 0 < σ n := by linarith [abs_nonneg C]
  have hσ2 : 0 < (σ n)^2 := pow_pos hσpos 2
  have hσ2' : 2 * C ≤ (σ n)^2 := by nlinarith [le_abs_self C, abs_nonneg C]
  have h : B n ω / (σ n)^2 ≤ 1/2 := by
    rw [div_le_iff₀ hσ2]; linarith
  rw [Real.dist_eq]
  exact le_abs.mpr (Or.inr (by linarith))

/-- Lines 2729–2735 (refined target `bracket-normalized-weak-law`): under (i) and
the self-normalised CLT, `M_n/⟨M⟩_n · 1{⟨M⟩_n > 0} → 0` in probability
(generic `B`). -/
theorem source_bracket_normalized_weak_law (P : Measure Ω) [IsProbabilityMeasure P]
    (M B : ℕ → Ω → ℝ) (hBm : ∀ n, Measurable (B n))
    (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n) (hσ : Tendsto σ atTop atTop)
    (hV : TendstoInMeasure P (fun n ω => B n ω / (σ n)^2) atTop (fun _ => 1))
    (hSN : TendstoInDistribution (sourceSelfNormalized M B) atTop id (fun _ => P)
      (gaussianReal 0 1)) :
    TendstoInMeasure P (sourceBracketNormalized M B) atTop (fun _ => 0) := by
  have hR := source_sigmaOverSqrt_tendsto P B σ hs hV
  let Q : ℕ → Ω → ℝ := fun n ω => sourceSigmaOverSqrt σ B n ω / σ n
  have hQm (n : ℕ) : Measurable (Q n) := (sourceSigmaOverSqrt_measurable σ B hBm n).div_const _
  have hQ : TendstoInMeasure P Q atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_dist] at hR ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hR 1 one_pos)
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hσ.eventually_gt_atTop (2/ε)] with n hn
    apply measure_mono
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    push Not at hlt
    apply absurd hω
    rw [not_le]
    have hσpos : 0 < σ n := (div_pos two_pos hε).trans hn
    rw [Real.dist_eq] at hlt ⊢
    have hR2 : |sourceSigmaOverSqrt σ B n ω| < 2 := by
      have := abs_sub_abs_le_abs_sub (sourceSigmaOverSqrt σ B n ω) 1
      simp only [abs_one] at this
      linarith
    simp only [Q, sub_zero, abs_div, abs_of_pos hσpos]
    rw [div_lt_iff₀ hσpos]
    have : 2 < ε * σ n := by
      have := (div_lt_iff₀ hε).mp hn; linarith
    linarith
  have h := hSN.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) hQ (fun n => (hQm n).aemeasurable)
  have e1 : (fun n ω => (fun p : ℝ × ℝ => p.1 * p.2) (sourceSelfNormalized M B n ω, Q n ω))
      = sourceBracketNormalized M B := by
    funext n ω
    simp only [sourceSelfNormalized, sourceBracketNormalized, Q, sourceSigmaOverSqrt]
    by_cases hb : 0 < B n ω
    · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb]
      have h1 := (hs n).ne'
      have h2 := (Real.sqrt_pos.mpr hb).ne'
      have h3 : Real.sqrt (B n ω) * Real.sqrt (B n ω) = B n ω := Real.mul_self_sqrt hb.le
      field_simp
      rw [Real.sq_sqrt hb.le]
    · simp [ite_eq_right hb]
  rw [e1] at h
  exact ProSto.Basics.source_tendstoInMeasure_of_law_ae_const _ _ 0
    (Eventually.of_forall fun ω => by simp) h

/-- Lines 2729–2735 for the martingale bracket under the hypotheses of `tlcmart`:
`⟨M⟩_n → ∞` in probability and `M_n/⟨M⟩_n · 1{⟨M⟩_n > 0} → 0` in probability. -/
theorem source_martingale_bracket_weak_law (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P)
    (hL2 : ∀ k, MemLp (M k) 2 P) (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n)
    (hσ : Tendsto σ atTop atTop)
    (hV : TendstoInMeasure P (fun n ω => obliqueBracket ℱ P M n ω / (σ n)^2) atTop (fun _ => 1))
    (hL : ∀ ε : ℝ, 0 < ε → TendstoInMeasure P
      (martingaleCltOriginalLindeberg P ℱ M σ ε) atTop (0 : Ω → ℝ)) :
    (∀ C : ℝ, Tendsto (fun n => P {ω | obliqueBracket ℱ P M n ω ≤ C}) atTop (𝓝 0)) ∧
    TendstoInMeasure P (sourceBracketNormalized M (obliqueBracket ℱ P M)) atTop (fun _ => 0) :=
  ⟨source_bracket_tendsto_infty_prob P _ σ hσ hV,
   source_bracket_normalized_weak_law P M _ (fun n => measurable_obliqueBracket ℱ M n) σ hs hσ hV
    (source_selfnormalized_martingale_clt P ℱ M hM hL2 σ hs hσ hV hL)⟩

end ProSto.Martingales
