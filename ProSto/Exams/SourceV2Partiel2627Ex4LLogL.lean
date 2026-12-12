import ProSto.Martingales.SourcePartiel2526DoobLog
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Process.HittingTime

/-!
# Partiel 2026–2027, exercise « Condition `L log L` et martingales sous-multiplicatives »
(questions 1–5)

Source: `partiel-prosto-2026-2027.tex`, statement lines 221–246, solution lines 644–690.

Standing model (lines 226–230): a probability space `(Ω, μ)`, a filtration `𝓕` indexed by `ℕ`,
a martingale `X` (`Martingale X 𝓕 μ`) with values in `[0,∞)` (`∀ n ω, 0 ≤ X n ω`) and
`X 0 = 1` almost surely.

* `log⁺` is Mathlib's `Real.posLog` (`= max 0 (log x)`), which agrees with the footnote
  convention on `[0,∞)` (`p2627_conventions`).
* `X_n^* = max_{k≤n} X_k` is the existing project object `partiel2526DoobStar X n`;
  `X_∞^* = sup_k X_k` is `p2627StarInf X : Ω → ℝ≥0∞` (an extended supremum).
* `T_λ = inf {n ≥ 0 : X_n > λ}` is Mathlib's `hittingAfter X (Ioi λ) 0 : Ω → WithTop ℕ`
  (`inf ∅ = ⊤`), and `X_T` is Mathlib's `stoppedValue X T`, only ever used on `{T < ∞}`
  (indicator of `{T ≤ n}`), as in the footnote.
* Expectations of nonnegative variables that may be infinite are Lebesgue integrals `∫⁻`
  (values in `[0,∞]`); real Bochner integrals are used only for integrable variables.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ProSto.Exams.P2627Ex4
noncomputable section

open ProSto.Martingales

/-- `X_∞^* = sup_{k ≥ 0} X_k`, as an extended nonnegative real (line 230). -/
def p2627StarInf {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ k, ENNReal.ofReal (X k ω)

/-- `T_λ = inf {n ≥ 0 : X_n > λ}` (line 240), Mathlib's hitting time, `⊤` if never hit. -/
abbrev p2627T {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) : Ω → WithTop ℕ :=
  hittingAfter X (Ioi r) 0

/-! ### Conventions (footnote, lines 223–225) -/

/-- Footnote, lines 223–225: `log⁺ x = max(log x, 0)` for `x > 0`, `log⁺ 0 = 0`,
`0 · log⁺ 0 = 0`; and `X_T` is only evaluated on `{T < ∞}`, where it is `X_k` on `{T = k}`. -/
theorem p2627_conventions {Ω : Type*} (X : ℕ → Ω → ℝ) :
    (∀ x : ℝ, 0 < x → log⁺ x = max (Real.log x) 0) ∧ log⁺ (0 : ℝ) = 0 ∧
    (0 : ℝ) * log⁺ (0 : ℝ) = 0 ∧
    (∀ (T : Ω → WithTop ℕ) (ω : Ω) (k : ℕ), T ω = k → stoppedValue X T ω = X k ω) := by
  refine ⟨fun x _ => max_comm _ _, by simp [Real.posLog], by simp, fun T ω k h => ?_⟩
  simp only [stoppedValue, h]; rfl

/-- Definition of `T_λ` (line 240): `T_λ ≤ k` whenever `X_k > λ`; `X_k ≤ λ` for `k < T_λ`;
`T_λ = ∞` iff `X_k ≤ λ` for all `k`; and `X_{T_λ} > λ` on `{T_λ < ∞}`. This characterizes the
infimum of `{n ≥ 0 : X_n > λ}` with `inf ∅ = ∞`. -/
theorem p2627T_spec {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (ω : Ω) :
    (∀ k : ℕ, r < X k ω → p2627T X r ω ≤ k) ∧
    (∀ k : ℕ, (k : WithTop ℕ) < p2627T X r ω → X k ω ≤ r) ∧
    (p2627T X r ω = ⊤ ↔ ∀ k, X k ω ≤ r) ∧
    (p2627T X r ω ≠ ⊤ → r < stoppedValue X (p2627T X r) ω) := by
  refine ⟨fun k hk => hittingAfter_le_of_mem (Nat.zero_le k) hk, fun k hk => ?_, ?_, fun h => ?_⟩
  · have := notMem_of_lt_hittingAfter hk (Nat.zero_le k)
    simpa using this
  · rw [hittingAfter_eq_top_iff]; simp
  · exact hittingAfter_mem_set_of_ne_top h

/-- `{T_λ ≤ n} = {X_n^* > λ}`. -/
theorem p2627T_le_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) (ω : Ω) :
    p2627T X r ω ≤ n ↔ r < partiel2526DoobStar X n ω := by
  show hittingAfter X (Ioi r) 0 ω ≤ n ↔ _
  rw [Nat.cast_withTop, hittingAfter_le_iff]
  constructor
  · rintro ⟨j, hj, hjs⟩
    exact lt_of_lt_of_le hjs (partiel2526DoobStar_ge n ω hj.2)
  · intro h
    by_contra hc
    push Not at hc
    have : partiel2526DoobStar X n ω ≤ r :=
      (partiel2526DoobStar_le_iff n ω r).2 fun k hk => by
        have := hc k ⟨Nat.zero_le k, hk⟩
        simpa using this
    linarith

/-! ### A Fubini–Tonelli identity (used for Q1, Q2, Q5) -/

/-- `∫_{(1,z)} dt/t = log⁺ z` for `z ≥ 0`. -/
theorem p2627_lintegral_inv_Ioo {z : ℝ} (hz : 0 ≤ z) :
    ∫⁻ t in Ioo 1 z, ENNReal.ofReal t⁻¹ = ENNReal.ofReal (log⁺ z) := by
  by_cases h1 : 1 < z
  · rw [setLIntegral_congr Ioo_ae_eq_Ioc]
    have hcont : ContinuousOn (fun t : ℝ => t⁻¹) (Icc 1 z) :=
      continuousOn_inv₀.mono fun t ht => by
        simp only [mem_compl_iff, mem_singleton_iff]; linarith [ht.1]
    have hint : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 1 z) :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · rw [← intervalIntegral.integral_of_le h1.le, integral_inv_of_pos one_pos (by linarith),
        div_one, Real.posLog_eq_log (by rw [abs_of_nonneg hz]; exact h1.le)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have := ht.1; positivity
  · push Not at h1
    rw [Ioo_eq_empty (by linarith), Measure.restrict_empty, lintegral_zero_measure,
      (Real.posLog_eq_zero_iff z).2 (by rw [abs_of_nonneg hz]; exact h1), ENNReal.ofReal_zero]

/-- Tonelli: for measurable `Y ≥ 0` and `Z ≥ 0`,
`∫_1^∞ E[Y 1_{Z > t}] dt/t = E[Y log⁺ Z]` in `[0,∞]`. -/
theorem p2627_tonelli_posLog {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [SFinite μ]
    {Y Z : Ω → ℝ} (hY : Measurable Y) (hZ : Measurable Z) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hZ0 : ∀ ω, 0 ≤ Z ω) :
    ∫⁻ t in Ioi 1, ENNReal.ofReal t⁻¹ * ∫⁻ ω in {ω | t < Z ω}, ENNReal.ofReal (Y ω) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (Y ω * log⁺ (Z ω)) ∂μ := by
  let K : ℝ → Ω → ℝ≥0∞ := fun t ω =>
    if t < Z ω then ENNReal.ofReal t⁻¹ * ENNReal.ofReal (Y ω) else 0
  have hK : Measurable (Function.uncurry K) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt measurable_fst (hZ.comp measurable_snd)
    · exact (ENNReal.measurable_ofReal.comp (measurable_fst.inv)).mul
        (ENNReal.measurable_ofReal.comp (hY.comp measurable_snd))
  have h1 : ∀ t, ENNReal.ofReal t⁻¹ * ∫⁻ ω in {ω | t < Z ω}, ENNReal.ofReal (Y ω) ∂μ =
      ∫⁻ ω, K t ω ∂μ := by
    intro t
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator (measurableSet_lt measurable_const hZ)]
    refine lintegral_congr fun ω => ?_
    simp only [K, Set.indicator, mem_ofPred_eq]
  have h2 : ∀ ω, ∫⁻ t in Ioi 1, K t ω = ENNReal.ofReal (Y ω * log⁺ (Z ω)) := by
    intro ω
    have hK' : ∀ t, K t ω = (Iio (Z ω)).indicator
        (fun t => ENNReal.ofReal (Y ω) * ENNReal.ofReal t⁻¹) t := by
      intro t
      simp only [K, Set.indicator, mem_Iio]
      split_ifs <;> simp [mul_comm]
    simp_rw [hK']
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      p2627_lintegral_inv_Ioo (hZ0 ω), ← ENNReal.ofReal_mul (hY0 ω)]
  simp_rw [h1]
  rw [lintegral_lintegral_swap hK.aemeasurable]
  exact lintegral_congr h2

/-! ### Question 1 (lines 232–234) and its solution (lines 648–651) -/

/-- Solution of Q1, lines 648–649: for `x ≥ 0`, `x log⁺ x = ∫_1^∞ x 1_{x > λ} dλ/λ`. -/
theorem source_p2627_q1_pointwise {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (x * log⁺ x) =
      ∫⁻ t in Ioi 1, ENNReal.ofReal (x * (Ioi t).indicator (fun _ => (1 : ℝ)) x / t) := by
  have := p2627_tonelli_posLog (Measure.dirac ()) (Y := fun _ => x) (Z := fun _ => x)
    measurable_const measurable_const (fun _ => hx) (fun _ => hx)
  simp only [lintegral_dirac] at this
  rw [← this]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := lt_trans one_pos ht
  by_cases h : t < x
  · have hs : {_u : Unit | t < x} = univ := by ext; simp [h]
    rw [hs, Measure.restrict_univ, lintegral_dirac, Set.indicator_of_mem (show x ∈ Ioi t from h),
      mul_one, ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le), div_eq_inv_mul]
  · have hs : {_u : Unit | t < x} = ∅ := by ext; simp [h]
    rw [hs, Measure.restrict_empty, lintegral_zero_measure, mul_zero,
      Set.indicator_of_notMem (show x ∉ Ioi t from h), mul_zero, zero_div, ENNReal.ofReal_zero]

/-- Q1, lines 232–234 (and solution, line 650): for every nonnegative random variable `X`,
`E[X log⁺ X] = ∫_1^∞ E[X 1_{X>λ}] dλ/λ`, as an identity in `[0,∞]`. -/
theorem source_p2627_q1 {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) :
    ∫⁻ ω, ENNReal.ofReal (X ω * log⁺ (X ω)) ∂μ =
      ∫⁻ t in Ioi 1, (∫⁻ ω in {ω | t < X ω}, ENNReal.ofReal (X ω) ∂μ) * ENNReal.ofReal t⁻¹ := by
  rw [← p2627_tonelli_posLog μ hX hX hX0 hX0]
  simp_rw [mul_comm]

/-! ### The standing martingale model -/

section Model

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℕ m0} {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem p2627_meas (hmart : Martingale X 𝓕 μ) (k : ℕ) : Measurable (X k) :=
  ((hmart.1 k).mono (𝓕.le k)).measurable

omit [IsProbabilityMeasure μ] in
theorem p2627_meas_F (hmart : Martingale X 𝓕 μ) (k : ℕ) : Measurable[𝓕 k] (X k) :=
  (hmart.1 k).measurable

/-- `E[X_n] = 1` for all `n` (martingale with `X_0 = 1` a.s.). -/
theorem p2627_integral_eq_one (hmart : Martingale X 𝓕 μ) (hX0 : X 0 =ᵐ[μ] 1) (n : ℕ) :
    ∫ ω, X n ω ∂μ = 1 := by
  have h := hmart.setIntegral_eq (Nat.zero_le n) (s := univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  rw [← h, integral_congr_ae hX0]
  simp

/-- Lines 226–230 (setting): `E[X_n] = 1`, `X_n^* = max_{k≤n} X_k` dominates and is attained,
`X_∞^* = sup_k X_k`, and the limit `X_∞ = lim X_n` exists and is finite almost surely
(convergence of the nonnegative martingale, bounded in `L¹`). -/
theorem source_p2627_setting (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) :
    (∀ n, ∫ ω, X n ω ∂μ = 1) ∧
    (∀ n ω, (∀ k ≤ n, X k ω ≤ partiel2526DoobStar X n ω) ∧
      ∃ k ≤ n, X k ω = partiel2526DoobStar X n ω) ∧
    (∀ ω, p2627StarInf X ω = ⨆ k, ENNReal.ofReal (X k ω)) ∧
    (∀ᵐ ω ∂μ, ∃ x : ℝ, Tendsto (fun n => X n ω) atTop (𝓝 x)) := by
  refine ⟨p2627_integral_eq_one hmart hX0, fun n ω => (source_partiel2526_doblog_notation X).2.2 n ω,
    fun ω => rfl, ?_⟩
  have hbdd : ∀ n, eLpNorm (X n) 1 μ ≤ 1 := by
    intro n
    rw [eLpNorm_one_eq_lintegral_eNorm]
    have : ∫⁻ ω, ‖X n ω‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (X n ω) ∂μ :=
      lintegral_congr fun ω => by rw [eNorm_eq_ofReal (hpos n ω)]
    rw [this, ← ofReal_integral_eq_lintegral_ofReal (hmart.integrable n)
      (ae_of_all _ (hpos n)), p2627_integral_eq_one hmart hX0, ENNReal.ofReal_one]
    exact (hmart.integrable n).1
  filter_upwards [hmart.submartingale.ae_tendsto_limitProcess
      ((iSup_le hbdd).trans_lt ENNReal.one_lt_top)] with ω hω
  exact ⟨_, hω⟩

/-! ### Question 2 (line 236) and its solution (lines 652–659) -/

/-- Solution of Q2, lines 652–654: Doob's maximal inequality with a strict level,
`λ P(X_n^* > λ) ≤ E[X_n 1_{X_n^* > λ}]` for every `λ > 0` (obtained from Mathlib's
`maximal_ineq` at the levels `λ + 1/(k+1) ↓ λ`). -/
theorem source_p2627_doob_strict (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r * μ {ω | r < partiel2526DoobStar X n ω} ≤
      ∫⁻ ω in {ω | r < partiel2526DoobStar X n ω}, ENNReal.ofReal (X n ω) ∂μ := by
  let A : ℕ → Set Ω := fun k => {ω | r + 1 / ((k : ℝ) + 1) ≤ partiel2526DoobStar X n ω}
  have hAmono : Monotone A := by
    intro i j hij ω hω
    simp only [A, mem_ofPred_eq] at hω ⊢
    have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    linarith
  have hU : (⋃ k, A k) = {ω | r < partiel2526DoobStar X n ω} := by
    ext ω; simp only [mem_iUnion, A, mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      exact ⟨k, by linarith⟩
  have hk : ∀ k, ENNReal.ofReal r * μ (A k) ≤
      ∫⁻ ω in {ω | r < partiel2526DoobStar X n ω}, ENNReal.ofReal (X n ω) ∂μ := by
    intro k
    have hs0 : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hmax := maximal_ineq hmart.submartingale (fun i ω => hpos i ω)
      (ε := (r + 1 / ((k : ℝ) + 1)).toNNReal) n
    rw [Real.coe_toNNReal _ (by linarith)] at hmax
    have hcoe : (((r + 1 / ((k : ℝ) + 1)).toNNReal : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (r + 1 / ((k : ℝ) + 1)) := rfl
    rw [hcoe] at hmax
    calc ENNReal.ofReal r * μ (A k) ≤ ENNReal.ofReal (r + 1 / ((k : ℝ) + 1)) * μ (A k) := by
          gcongr; linarith
      _ ≤ ENNReal.ofReal (∫ ω in A k, X n ω ∂μ) := hmax
      _ = ∫⁻ ω in A k, ENNReal.ofReal (X n ω) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal (hmart.integrable n).integrableOn
            (ae_of_all _ fun ω => hpos n ω)
      _ ≤ _ := lintegral_mono_set (hU ▸ subset_iUnion A k)
  have ht : Tendsto (fun k => ENNReal.ofReal r * μ (A k)) atTop
      (𝓝 (ENNReal.ofReal r * μ {ω | r < partiel2526DoobStar X n ω})) := by
    rw [← hU]
    exact ENNReal.Tendsto.const_mul (tendsto_measure_iUnion_atTop hAmono)
      (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto' ht hk

omit [IsProbabilityMeasure μ] in
theorem p2627_star_ge_one (hX0 : X 0 =ᵐ[μ] 1) (n : ℕ) :
    ∀ᵐ ω ∂μ, 1 ≤ partiel2526DoobStar X n ω := by
  filter_upwards [hX0] with ω h
  have := partiel2526DoobStar_ge (X := X) n ω (Nat.zero_le n)
  simp only [Pi.one_apply] at h
  linarith

/-- Solution of Q2, lines 655–659, each step: since `X_n^* ≥ X_0 = 1`,
`E[X_n^*] = 1 + ∫_1^∞ P(X_n^* > λ) dλ ≤ 1 + ∫_1^∞ E[X_n 1_{X_n^*>λ}] dλ/λ = 1 + E[X_n log⁺ X_n^*]`
(Doob, then Fubini–Tonelli), in `[0,∞]`. -/
theorem source_p2627_q2_chain (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (partiel2526DoobStar X n ω) ∂μ =
      1 + ∫⁻ t in Ioi 1, μ {ω | t < partiel2526DoobStar X n ω} ∧
    ∫⁻ t in Ioi 1, μ {ω | t < partiel2526DoobStar X n ω} ≤
      ∫⁻ t in Ioi 1, ENNReal.ofReal t⁻¹ *
        ∫⁻ ω in {ω | t < partiel2526DoobStar X n ω}, ENNReal.ofReal (X n ω) ∂μ ∧
    ∫⁻ t in Ioi 1, ENNReal.ofReal t⁻¹ *
        ∫⁻ ω in {ω | t < partiel2526DoobStar X n ω}, ENNReal.ofReal (X n ω) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (X n ω * log⁺ (partiel2526DoobStar X n ω)) ∂μ := by
  have hm := p2627_meas hmart
  have hSm := partiel2526DoobStar_measurable hm n
  have hSnn : ∀ ω, 0 ≤ partiel2526DoobStar X n ω := partiel2526DoobStar_nonneg (fun k ω => hpos k ω) n
  have hge := p2627_star_ge_one hX0 n
  refine ⟨?_, ?_, p2627_tonelli_posLog μ (hm n) hSm (hpos n) hSnn⟩
  · rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hSnn) hSm.aemeasurable,
      ← Ioc_union_Ioi_eq_Ioi zero_le_one,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    congr 1
    have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, μ {ω | t < partiel2526DoobStar X n ω} = 1 := by
      intro t ht
      have hae : ∀ᵐ ω ∂μ, t < partiel2526DoobStar X n ω := by
        filter_upwards [hge] with ω h; exact lt_of_lt_of_le ht.2 h
      rw [(ae_iff_measure_eq (measurableSet_lt measurable_const hSm).nullMeasurableSet).1 hae,
        measure_univ]
    rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm, setLIntegral_congr_fun measurableSet_Ioo h1,
      setLIntegral_const, Real.volume_Ioo, one_mul, sub_zero, ENNReal.ofReal_one]
  · refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans one_pos ht
    have hone : ENNReal.ofReal t⁻¹ * ENNReal.ofReal t = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le), inv_mul_cancel₀ ht0.ne', ENNReal.ofReal_one]
    calc μ {ω | t < partiel2526DoobStar X n ω}
        = ENNReal.ofReal t⁻¹ * (ENNReal.ofReal t * μ {ω | t < partiel2526DoobStar X n ω}) := by
          rw [← mul_assoc, hone, one_mul]
      _ ≤ _ := mul_le_mul_right (source_p2627_doob_strict hmart hpos n ht0) _

/-- Q2, line 236: for every `n ≥ 0`, `E[X_n^*] ≤ 1 + E[X_n log⁺ X_n^*]` in `[0,∞]`. -/
theorem source_p2627_q2 (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (partiel2526DoobStar X n ω) ∂μ ≤
      1 + ∫⁻ ω, ENNReal.ofReal (X n ω * log⁺ (partiel2526DoobStar X n ω)) ∂μ := by
  obtain ⟨h1, h2, h3⟩ := source_p2627_q2_chain hmart hpos hX0 n
  rw [h1, ← h3]
  gcongr

/-! ### Question 3 (lines 237–238) and its solution (lines 661–672) -/

/-- Hint of Q3 (line 238) and its proof (lines 661–664): `u log(1/u) ≤ 1/e` for `u > 0`,
and `x log⁺ y ≤ x log⁺ x + y/e` for all `x, y ≥ 0` (including the case `x = 0` and `y ≤ 1`). -/
theorem source_p2627_q3_hint :
    (∀ u : ℝ, 0 < u → u * Real.log (1 / u) ≤ 1 / Real.exp 1) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x * log⁺ y ≤ x * log⁺ x + y / Real.exp 1) := by
  refine ⟨fun u hu => ?_, fun x y hx hy => partiel2526_mul_posLog_le hx hy⟩
  have h := partiel2526_log_le_div_exp (one_div_pos.2 hu)
  have : u * (1 / u / Real.exp 1) = 1 / Real.exp 1 := by field_simp
  calc u * Real.log (1 / u) ≤ u * (1 / u / Real.exp 1) := mul_le_mul_of_nonneg_left h hu.le
    _ = _ := this

/-- Solution of Q3, lines 665–668: `E[X_n^*] ≤ 1 + E[X_n log⁺ X_n] + E[X_n^*]/e` in `[0,∞]`. -/
theorem source_p2627_q3_step (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (partiel2526DoobStar X n ω) ∂μ ≤
      1 + ∫⁻ ω, ENNReal.ofReal (X n ω * log⁺ (X n ω)) ∂μ +
        ENNReal.ofReal (Real.exp 1)⁻¹ * ∫⁻ ω, ENNReal.ofReal (partiel2526DoobStar X n ω) ∂μ := by
  have hm := p2627_meas hmart
  have hSm := partiel2526DoobStar_measurable hm n
  have hSnn : ∀ ω, 0 ≤ partiel2526DoobStar X n ω := partiel2526DoobStar_nonneg (fun k ω => hpos k ω) n
  refine (source_p2627_q2 hmart hpos hX0 n).trans ?_
  rw [add_assoc]
  gcongr 1 + ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (f := fun ω => ENNReal.ofReal (X n ω * log⁺ (X n ω)))
      (ENNReal.measurable_ofReal.comp ((hm n).mul (partiel2526_measurable_posLog (hm n))))]
  refine lintegral_mono fun ω => ?_
  have h := partiel2526_mul_posLog_le (hpos n ω) (hSnn ω)
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (Real.exp_pos 1).le),
    ← ENNReal.ofReal_add (mul_nonneg (hpos n ω) Real.posLog_nonneg)
      (mul_nonneg (inv_nonneg.2 (Real.exp_pos 1).le) (hSnn ω))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_eq_inv_mul] at h
  exact h

/-- Solution of Q3, lines 670–672: `X_n^* ≤ ∑_{k≤n} X_k`, hence `E[X_n^*] ≤ n+1 < ∞`, so the
last term can be subtracted. -/
theorem source_p2627_q3_finite (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) (n : ℕ) :
    (∀ ω, partiel2526DoobStar X n ω ≤ ∑ k ∈ Finset.range (n+1), X k ω) ∧
    ∫⁻ ω, ENNReal.ofReal (partiel2526DoobStar X n ω) ∂μ ≤ ENNReal.ofReal ((n : ℝ) + 1) ∧
    ∫⁻ ω, ENNReal.ofReal (partiel2526DoobStar X n ω) ∂μ < ∞ := by
  have hm := p2627_meas hmart
  have hS := partiel2526DoobStar_integrable hm hmart.integrable (fun k ω => hpos k ω) n
  have hSnn : ∀ ω, 0 ≤ partiel2526DoobStar X n ω := partiel2526DoobStar_nonneg (fun k ω => hpos k ω) n
  have hle : ∫⁻ ω, ENNReal.ofReal (partiel2526DoobStar X n ω) ∂μ ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hS (ae_of_all _ hSnn)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ ω, partiel2526DoobStar X n ω ∂μ ≤ ∫ ω, ∑ k ∈ Finset.range (n+1), X k ω ∂μ :=
          integral_mono hS (integrable_finsetSum _ fun k _ => hmart.integrable k)
            (partiel2526DoobStar_le_sum (fun k ω => hpos k ω) n)
      _ = (n : ℝ) + 1 := by
          rw [integral_finsetSum _ fun k _ => hmart.integrable k]
          simp [p2627_integral_eq_one hmart hX0]
  exact ⟨partiel2526DoobStar_le_sum (fun k ω => hpos k ω) n, hle,
    lt_of_le_of_lt hle ENNReal.ofReal_lt_top⟩

/-- Q3, line 237: `E[X_n^*] ≤ e/(e-1) (1 + E[X_n log⁺ X_n])` for every `n`, in `[0,∞]`
(no integrability assumption). -/
theorem source_p2627_q3 (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (partiel2526DoobStar X n ω) ∂μ ≤
      ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) *
        (1 + ∫⁻ ω, ENNReal.ofReal (X n ω * log⁺ (X n ω)) ∂μ) := by
  have h99 := source_p2627_q3_step hmart hpos hX0 n
  have hfin := (source_p2627_q3_finite hmart hpos hX0 n).2.2.ne
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  have hc : 0 < Real.exp 1 / (Real.exp 1 - 1) := div_pos he he1
  set A := ∫⁻ ω, ENNReal.ofReal (partiel2526DoobStar X n ω) ∂μ with hA
  set B := ∫⁻ ω, ENNReal.ofReal (X n ω * log⁺ (X n ω)) ∂μ with hB
  by_cases hBt : B = ∞
  · rw [hBt, add_top, ENNReal.mul_top (by simpa using hc)]
    exact le_top
  have ha : A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hfin).symm
  have hb : B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hBt).symm
  have ha0 : 0 ≤ A.toReal := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ B.toReal := ENNReal.toReal_nonneg
  rw [ha, hb, ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (inv_nonneg.2 he.le),
    ← ENNReal.ofReal_add zero_le_one hb0,
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at h99
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h99
  rw [ha, hb, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hb0,
    ← ENNReal.ofReal_mul hc.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ he1]
  have key : A.toReal * (Real.exp 1 - 1) = Real.exp 1 * (A.toReal - (Real.exp 1)⁻¹ * A.toReal) := by
    field_simp
  rw [key]
  exact mul_le_mul_of_nonneg_left (by linarith) he.le

/-! ### Question 4 (lines 239–245) and its solution (lines 673–680) -/

omit [IsProbabilityMeasure μ] in
theorem p2627T_isStoppingTime (hmart : Martingale X 𝓕 μ) (r : ℝ) :
    IsStoppingTime 𝓕 (p2627T X r) :=
  hmart.1.adapted.isStoppingTime_hittingAfter measurableSet_Ioi

/-- Decomposition along the values of a (possibly infinite) time `T`. -/
theorem p2627_indicator_le_eq_sum {Ω' : Type*} (T : Ω' → WithTop ℕ) (h : ℕ → Ω' → ℝ) (n : ℕ)
    (ω : Ω') :
    {ω | T ω ≤ n}.indicator (fun ω => h (T ω).untopA ω) ω =
      ∑ k ∈ Finset.range (n+1), {ω | T ω = k}.indicator (h k) ω := by
  cases hT : T ω with
  | top => simp [Set.indicator, hT]
  | coe j =>
    simp only [Set.indicator, mem_ofPred_eq, hT, Nat.cast_withTop, WithTop.coe_le_coe,
      WithTop.coe_eq_coe]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    rfl

omit [IsProbabilityMeasure μ] in
theorem p2627_measurableSet_eq {T : Ω → WithTop ℕ} (hT : IsStoppingTime 𝓕 T) (k : ℕ) :
    MeasurableSet[𝓕 k] {ω | T ω = k} := by
  have := hT.measurableSet_eq k
  rwa [← Nat.cast_withTop] at this

omit [IsProbabilityMeasure μ] in
theorem p2627_measurableSet_le {T : Ω → WithTop ℕ} (hT : IsStoppingTime 𝓕 T) (k : ℕ) :
    MeasurableSet[𝓕 k] {ω | T ω ≤ k} := by
  have := hT k
  rwa [← Nat.cast_withTop] at this

omit [IsProbabilityMeasure μ] in
theorem p2627_measurableSet_gt {T : Ω → WithTop ℕ} (hT : IsStoppingTime 𝓕 T) (k : ℕ) :
    MeasurableSet[𝓕 k] {ω | (k : WithTop ℕ) < T ω} := by
  have : {ω | (k : WithTop ℕ) < T ω} = {ω | T ω ≤ k}ᶜ := by ext ω; simp
  rw [this]
  exact (p2627_measurableSet_le hT k).compl

omit [IsProbabilityMeasure μ] in
theorem p2627_integrable_stopped (hmart : Martingale X 𝓕 μ) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime 𝓕 T) (n : ℕ) :
    Integrable ({ω | T ω ≤ n}.indicator (stoppedValue X T)) μ := by
  have : {ω | T ω ≤ n}.indicator (stoppedValue X T) =
      fun ω => ∑ k ∈ Finset.range (n+1), {ω | T ω = k}.indicator (X k) ω :=
    funext fun ω => p2627_indicator_le_eq_sum T X n ω
  rw [this]
  exact integrable_finsetSum _ fun k _ =>
    (hmart.integrable k).indicator (𝓕.le k _ (p2627_measurableSet_eq hT k))

/-- Solution of Q4, lines 673–676: the stopping theorem at the bounded time `T_λ ∧ n` gives
`1 = E[X_{T_λ} 1_{T_λ ≤ n}] + E[X_n 1_{T_λ > n}]`. -/
theorem source_p2627_q4_stopping (hmart : Martingale X 𝓕 μ) (hX0 : X 0 =ᵐ[μ] 1) (r : ℝ)
    (n : ℕ) :
    1 = ∫ ω, {ω | p2627T X r ω ≤ n}.indicator (stoppedValue X (p2627T X r)) ω ∂μ +
      ∫ ω, {ω | (n : WithTop ℕ) < p2627T X r ω}.indicator (X n) ω ∂μ := by
  set T := p2627T X r
  have hT := p2627T_isStoppingTime hmart r
  have hTn := hT.min_const n
  have h0 : IsStoppingTime 𝓕 (fun _ : Ω => ((0 : ℕ) : WithTop ℕ)) := isStoppingTime_const 𝓕 0
  have hle : (fun _ : Ω => ((0 : ℕ) : WithTop ℕ)) ≤ fun ω => min (T ω) n := fun ω => by
    simp
  have hbdd : ∀ ω, min (T ω) (n : WithTop ℕ) ≤ n := fun ω => min_le_right _ _
  have h1 := hmart.submartingale.expected_stoppedValue_mono h0 hTn hle hbdd
  have h2 := hmart.neg.submartingale.expected_stoppedValue_mono h0 hTn hle hbdd
  have hneg : ∀ τ : Ω → WithTop ℕ, stoppedValue (-X) τ = -stoppedValue X τ := fun τ => rfl
  rw [hneg, hneg] at h2
  simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff] at h2
  have heq := le_antisymm h1 h2
  have hc0 : stoppedValue X (fun _ : Ω => ((0 : ℕ) : WithTop ℕ)) = X 0 := by
    funext ω; rfl
  rw [hc0] at heq
  have hX0' : ∫ ω, X 0 ω ∂μ = 1 := p2627_integral_eq_one hmart hX0 0
  have hpt : stoppedValue X (fun ω => min (T ω) n) = fun ω =>
      {ω | T ω ≤ n}.indicator (stoppedValue X T) ω +
        {ω | (n : WithTop ℕ) < T ω}.indicator (X n) ω := by
    funext ω
    by_cases h : T ω ≤ n
    · simp [stoppedValue, Set.indicator, h, not_lt.2 h]
    · have h' : (n : WithTop ℕ) < T ω := not_le.1 h
      simp only [stoppedValue, Set.indicator, mem_ofPred_eq, h, h', ite_false, ite_true, zero_add,
        min_eq_right h'.le]
      rfl
  have hint2 : Integrable ({ω | (n : WithTop ℕ) < T ω}.indicator (X n)) μ :=
    (hmart.integrable n).indicator (𝓕.le n _ (p2627_measurableSet_gt hT n))
  change ∫ x, X 0 x ∂μ = ∫ x, stoppedValue X (fun ω => min (T ω) (n : WithTop ℕ)) x ∂μ at heq
  rw [hpt, integral_add (p2627_integrable_stopped hmart hT n) hint2] at heq
  rw [← heq, hX0']

/-- Q4, lines 242–245, and solution line 678: for `λ > 1` and `n ≥ 0`,
`E[X_{T_λ} 1_{T_λ ≤ n}] = E[X_n 1_{T_λ ≤ n}]` (comparing with `E[X_n] = 1`). -/
theorem source_p2627_q4 (hmart : Martingale X 𝓕 μ) (hX0 : X 0 =ᵐ[μ] 1) (r : ℝ) (n : ℕ) :
    ∫ ω, {ω | p2627T X r ω ≤ n}.indicator (stoppedValue X (p2627T X r)) ω ∂μ =
      ∫ ω, {ω | p2627T X r ω ≤ n}.indicator (X n) ω ∂μ := by
  have h101 := source_p2627_q4_stopping hmart hX0 r n
  have hT := p2627T_isStoppingTime hmart r
  have hA : MeasurableSet {ω | p2627T X r ω ≤ n} := 𝓕.le n _ (p2627_measurableSet_le hT n)
  have hsplit : ∫ ω, X n ω ∂μ = ∫ ω, {ω | p2627T X r ω ≤ n}.indicator (X n) ω ∂μ +
      ∫ ω, {ω | (n : WithTop ℕ) < p2627T X r ω}.indicator (X n) ω ∂μ := by
    have hc : {ω | (n : WithTop ℕ) < p2627T X r ω} = {ω | p2627T X r ω ≤ n}ᶜ := by
      ext ω; simp
    rw [hc, ← integral_add ((hmart.integrable n).indicator hA)
      ((hmart.integrable n).indicator hA.compl)]
    congr 1; funext ω
    rw [Set.indicator_self_add_compl_apply]
  rw [p2627_integral_eq_one hmart hX0] at hsplit
  linarith

omit [IsProbabilityMeasure μ] in
/-- Solution of Q4, lines 679–680: almost surely on `{T_λ ≤ n}`, `T_λ ≥ 1` (as `X_0 = 1 < λ`)
and `λ < X_{T_λ} ≤ c X_{T_λ - 1} ≤ c λ`. -/
theorem source_p2627_q4_bounds (hX0 : X 0 =ᵐ[μ] 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) {r : ℝ} (hr : 1 < r) (n : ℕ) :
    ∀ᵐ ω ∂μ, p2627T X r ω ≤ n →
      1 ≤ (p2627T X r ω).untopA ∧ r < stoppedValue X (p2627T X r) ω ∧
      stoppedValue X (p2627T X r) ω ≤ c * X ((p2627T X r ω).untopA - 1) ω ∧
      X ((p2627T X r ω).untopA - 1) ω ≤ r ∧ stoppedValue X (p2627T X r) ω ≤ c * r := by
  filter_upwards [hX0, hc] with ω h0 hcω hle
  have htop : p2627T X r ω ≠ ⊤ := ne_top_of_le_ne_top (WithTop.natCast_ne_top n) hle
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.1 htop
  have hju : (p2627T X r ω).untopA = j := by rw [← hj]; rfl
  have hsv : stoppedValue X (p2627T X r) ω = X j ω := by
    simp only [stoppedValue, hju]
  obtain ⟨_, hlt, _, hmem⟩ := p2627T_spec X r ω
  have hXj : r < X j ω := hsv ▸ hmem htop
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp only [Pi.one_apply] at h0; linarith
    · exact h
  have hprev : X (j - 1) ω ≤ r := by
    refine hlt (j - 1) ?_
    rw [← hj, Nat.cast_withTop, WithTop.coe_lt_coe]
    omega
  have hstep := hcω j hj1
  rw [hju, hsv]
  refine ⟨hj1, hXj, hstep, hprev, ?_⟩
  calc X j ω ≤ c * X (j - 1) ω := hstep
    _ ≤ c * r := mul_le_mul_of_nonneg_left hprev (by linarith)

/-! ### Question 5 (line 246) and its solution (lines 681–690) -/

/-- Solution of Q5, lines 681–685: `{X_n > λ} ⊆ {T_λ ≤ n}`, hence
`E[X_n 1_{X_n>λ}] ≤ E[X_{T_λ} 1_{T_λ≤n}] ≤ cλ P(X_n^* > λ)`. -/
theorem source_p2627_q5_level (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) {r : ℝ} (hr : 1 < r) (n : ℕ) :
    {ω | r < X n ω} ⊆ {ω | p2627T X r ω ≤ n} ∧
    ∫ ω, {ω | r < X n ω}.indicator (X n) ω ∂μ ≤
      ∫ ω, {ω | p2627T X r ω ≤ n}.indicator (stoppedValue X (p2627T X r)) ω ∂μ ∧
    ∫ ω, {ω | p2627T X r ω ≤ n}.indicator (stoppedValue X (p2627T X r)) ω ∂μ ≤
      c * r * μ.real {ω | r < partiel2526DoobStar X n ω} := by
  have hT := p2627T_isStoppingTime hmart r
  have hA : MeasurableSet {ω | p2627T X r ω ≤ n} := 𝓕.le n _ (p2627_measurableSet_le hT n)
  have hsub : {ω | r < X n ω} ⊆ {ω | p2627T X r ω ≤ n} := fun ω h =>
    (p2627T_spec X r ω).1 n h
  refine ⟨hsub, ?_, ?_⟩
  · rw [source_p2627_q4 hmart hX0 r n]
    refine integral_mono ((hmart.integrable n).indicator
      (measurableSet_lt measurable_const (p2627_meas hmart n)))
      ((hmart.integrable n).indicator hA) fun ω => ?_
    exact Set.indicator_le_indicator_of_subset hsub (fun ω => hpos n ω) ω
  · have hset : {ω | p2627T X r ω ≤ n} = {ω | r < partiel2526DoobStar X n ω} := by
      ext ω; exact p2627T_le_iff X r n ω
    calc ∫ ω, {ω | p2627T X r ω ≤ n}.indicator (stoppedValue X (p2627T X r)) ω ∂μ
        ≤ ∫ ω, {ω | p2627T X r ω ≤ n}.indicator (fun _ => c * r) ω ∂μ := by
          refine integral_mono_ae (p2627_integrable_stopped hmart hT n)
            ((integrable_const _).indicator hA) ?_
          filter_upwards [source_p2627_q4_bounds hX0 hc1 hc hr n] with ω hω
          by_cases h : p2627T X r ω ≤ n
          · simp only [Set.indicator, mem_ofPred_eq, h, ite_true]
            exact (hω h).2.2.2.2
          · simp [Set.indicator, h]
      _ = c * r * μ.real {ω | r < partiel2526DoobStar X n ω} := by
          rw [integral_indicator_const _ hA, smul_eq_mul, hset, mul_comm]

/-- Solution of Q5, lines 687–690, each step, in `[0,∞]`:
`E[X_n log⁺ X_n] ≤ c ∫_1^∞ P(X_n^* > λ) dλ = c (E[X_n^*] - 1) ≤ c E[X_n^*]`. -/
theorem source_p2627_q5_chain (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (X n ω * log⁺ (X n ω)) ∂μ ≤
      ENNReal.ofReal c * ∫⁻ t in Ioi 1, μ {ω | t < partiel2526DoobStar X n ω} ∧
    ENNReal.ofReal c * ∫⁻ t in Ioi 1, μ {ω | t < partiel2526DoobStar X n ω} =
      ENNReal.ofReal c * (∫⁻ ω, ENNReal.ofReal (partiel2526DoobStar X n ω) ∂μ - 1) ∧
    ENNReal.ofReal c * (∫⁻ ω, ENNReal.ofReal (partiel2526DoobStar X n ω) ∂μ - 1) ≤
      ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (partiel2526DoobStar X n ω) ∂μ := by
  have hm := p2627_meas hmart
  refine ⟨?_, ?_, mul_le_mul_right tsub_le_self _⟩
  · rw [← p2627_tonelli_posLog μ (hm n) (hm n) (hpos n) (hpos n),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans one_pos ht
    obtain ⟨_, h2, h3⟩ := source_p2627_q5_level hmart hpos hX0 hc1 hc ht n
    have hmeas : MeasurableSet {ω | t < X n ω} := measurableSet_lt measurable_const (hm n)
    have hE : ∫⁻ ω in {ω | t < X n ω}, ENNReal.ofReal (X n ω) ∂μ ≤
        ENNReal.ofReal c * (ENNReal.ofReal t * μ {ω | t < partiel2526DoobStar X n ω}) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hmart.integrable n).integrableOn
        (ae_of_all _ fun ω => hpos n ω), ← integral_indicator hmeas,
        ← ofReal_measureReal, ← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_assoc]
      exact h2.trans h3
    have hone : ENNReal.ofReal t⁻¹ * ENNReal.ofReal t = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le), inv_mul_cancel₀ ht0.ne', ENNReal.ofReal_one]
    calc ENNReal.ofReal t⁻¹ * ∫⁻ ω in {ω | t < X n ω}, ENNReal.ofReal (X n ω) ∂μ
        ≤ ENNReal.ofReal t⁻¹ *
            (ENNReal.ofReal c * (ENNReal.ofReal t * μ {ω | t < partiel2526DoobStar X n ω})) :=
          mul_le_mul_right hE _
      _ = ENNReal.ofReal c * μ {ω | t < partiel2526DoobStar X n ω} := by
          rw [mul_left_comm, ← mul_assoc (ENNReal.ofReal t⁻¹), hone, one_mul]
  · congr 1
    have h1 := (source_p2627_q2_chain hmart hpos hX0 n).1
    exact ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top (by rw [h1, add_comm])

/-- Q5, line 246: under `X_n ≤ c X_{n-1}`, `E[X_n log⁺ X_n] ≤ c E[X_n^*]` for every `n`,
in `[0,∞]`. -/
theorem source_p2627_q5 (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω)
    (hX0 : X 0 =ᵐ[μ] 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ᵐ ω ∂μ, ∀ n ≥ 1, X n ω ≤ c * X (n - 1) ω) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (X n ω * log⁺ (X n ω)) ∂μ ≤
      ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (partiel2526DoobStar X n ω) ∂μ := by
  obtain ⟨h1, h2, h3⟩ := source_p2627_q5_chain hmart hpos hX0 hc1 hc n
  exact h1.trans (h2 ▸ h3)

end Model

end
end ProSto.Exams.P2627Ex4
