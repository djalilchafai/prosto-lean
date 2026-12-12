import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! partiel-prosto-2025-2026.tex, exercise "Une forme logarithmique de
l'inégalité maximale de Doob" (lines 224–240) and its solution (lines 599–631).

Standing model: a probability space `(Ω, μ)`, a filtration `𝓕` indexed by `ℕ`,
a nonnegative submartingale `X` (`Submartingale X 𝓕 μ`, `0 ≤ X`), and
`X_n^* = max_{k ≤ n} X_k` (`partiel2526DoobStar X n`).  `log⁺` is Mathlib's
`Real.posLog = max 0 log`, which is the source `(log x)^+` (we only apply it to
nonnegative arguments).  Expectations that can be infinite are stated with the
Lebesgue integral `∫⁻`; real-valued versions carry the needed integrability. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

namespace ProSto.Martingales
noncomputable section

/-- `X_n^* = max_{k ≤ n} X_k` (the set used by Mathlib's `maximal_ineq`). -/
def partiel2526DoobStar {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun k => X k ω)

section Basic

variable {Ω : Type*} {X : ℕ → Ω → ℝ}

theorem partiel2526DoobStar_le_iff (n : ℕ) (ω : Ω) (c : ℝ) :
    partiel2526DoobStar X n ω ≤ c ↔ ∀ k ≤ n, X k ω ≤ c := by
  simp [partiel2526DoobStar, Finset.sup'_le_iff]

theorem partiel2526DoobStar_ge (n : ℕ) (ω : Ω) {k : ℕ} (hk : k ≤ n) :
    X k ω ≤ partiel2526DoobStar X n ω :=
  Finset.le_sup' (fun k => X k ω) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

theorem partiel2526DoobStar_nonneg (hpos : 0 ≤ X) (n : ℕ) (ω : Ω) :
    0 ≤ partiel2526DoobStar X n ω :=
  (hpos 0 ω).trans (partiel2526DoobStar_ge n ω (Nat.zero_le n))

theorem partiel2526DoobStar_le_sum (hpos : 0 ≤ X) (n : ℕ) (ω : Ω) :
    partiel2526DoobStar X n ω ≤ ∑ k ∈ Finset.range (n+1), X k ω := by
  refine Finset.sup'_le _ _ fun k hk => ?_
  exact Finset.single_le_sum (fun j _ => hpos j ω) hk

variable {m0 : MeasurableSpace Ω}

theorem partiel2526DoobStar_measurable (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    Measurable (partiel2526DoobStar X n) :=
  Finset.measurable_range_sup'' fun k _ => hX k

theorem partiel2526DoobStar_integrable {μ : Measure Ω} (hX : ∀ k, Measurable (X k))
    (hint : ∀ k, Integrable (X k) μ) (hpos : 0 ≤ X) (n : ℕ) :
    Integrable (partiel2526DoobStar X n) μ := by
  refine Integrable.mono' (integrable_finsetSum (Finset.range (n+1)) fun k _ => hint k)
    (partiel2526DoobStar_measurable hX n).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  show ‖partiel2526DoobStar X n ω‖ ≤ ∑ k ∈ Finset.range (n+1), X k ω
  rw [Real.norm_eq_abs, abs_of_nonneg (partiel2526DoobStar_nonneg hpos n ω)]
  exact partiel2526DoobStar_le_sum hpos n ω

end Basic

theorem partiel2526_measurable_posLog {Ω : Type*} {m0 : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable f) : Measurable fun ω => log⁺ (f ω) := by
  have : (fun ω => log⁺ (f ω)) = fun ω => max 0 (Real.log (f ω)) := rfl
  rw [this]
  exact measurable_const.max (Real.measurable_log.comp hf)

/-! ### Notation (lines 226–228) -/

/-- Lines 226–228: `x^+ = max(0,x) = x 1_{x ≥ 0}`, `log^+(x) = (log x)^+`, and
`X_n^* = max_{k≤n} X_k` dominates each `X_k`, `k ≤ n`, and is attained. -/
theorem source_partiel2526_doblog_notation {Ω : Type*} (X : ℕ → Ω → ℝ) :
    (∀ x : ℝ, max 0 x = x * ({y : ℝ | 0 ≤ y}.indicator (fun _ => (1 : ℝ)) x)) ∧
    (∀ x : ℝ, log⁺ x = max 0 (Real.log x)) ∧
    (∀ n ω, (∀ k ≤ n, X k ω ≤ partiel2526DoobStar X n ω) ∧
      ∃ k ≤ n, X k ω = partiel2526DoobStar X n ω) := by
  refine ⟨fun x => ?_, fun x => rfl, fun n ω => ⟨fun k hk => partiel2526DoobStar_ge n ω hk, ?_⟩⟩
  · by_cases hx : 0 ≤ x
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx, (not_le.1 hx).le]
  · obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one (fun k => X k ω)
    exact ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), he.symm⟩

/-! ### Elementary inequalities -/

theorem partiel2526_log_le_div_exp {t : ℝ} (ht : 0 < t) : Real.log t ≤ t / Real.exp 1 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 := Real.log_le_sub_one_of_pos (div_pos ht he)
  rw [Real.log_div ht.ne' he.ne', Real.log_exp] at h1
  linarith

/-- Line 234 / line 617: `a log b ≤ a (log a)^+ + b/e` for `a > 0`, `b > 0`. -/
theorem source_partiel2526_doblog_alogb {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log b ≤ a * log⁺ a + b / Real.exp 1 := by
  have h1 : Real.log b = Real.log a + Real.log (b / a) := by
    rw [Real.log_div hb.ne' ha.ne']; ring
  have h2 := partiel2526_log_le_div_exp (div_pos hb ha)
  have h3 : Real.log a ≤ log⁺ a := le_max_right _ _
  have h4 : a * Real.log (b / a) ≤ b / Real.exp 1 := by
    calc a * Real.log (b / a) ≤ a * (b / a / Real.exp 1) :=
          mul_le_mul_of_nonneg_left h2 ha.le
      _ = b / Real.exp 1 := by field_simp
  rw [h1, mul_add]
  nlinarith

/-- Pointwise form used in the solution (cases `a = 0`, `b ≤ 1` included):
`a log⁺ b ≤ a log⁺ a + b/e` for `a, b ≥ 0`. -/
theorem partiel2526_mul_posLog_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * log⁺ b ≤ a * log⁺ a + b / Real.exp 1 := by
  have hpa : 0 ≤ a * log⁺ a := mul_nonneg ha Real.posLog_nonneg
  have hpb : 0 ≤ b / Real.exp 1 := div_nonneg hb (Real.exp_pos 1).le
  by_cases hb1 : b ≤ 1
  · have : log⁺ b = 0 := (Real.posLog_eq_zero_iff b).2 (by rw [abs_of_nonneg hb]; exact hb1)
    rw [this, mul_zero]; linarith
  · push Not at hb1
    rw [Real.posLog_eq_log (by rw [abs_of_nonneg hb]; exact hb1.le)]
    rcases ha.eq_or_lt with h | h
    · subst h; simp; exact hpb
    · exact source_partiel2526_doblog_alogb h (by linarith)

/-- `∫_{(0,a]} c/(1+x) dx = c log(1+a)` as a Lebesgue integral. -/
theorem partiel2526_lintegral_Ioc_div_one_add {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) :
    ∫⁻ x in Ioc 0 a, ENNReal.ofReal (c / (1 + x)) = ENNReal.ofReal (c * Real.log (1 + a)) := by
  have hcont : ContinuousOn (fun x : ℝ => c / (1 + x)) (Icc 0 a) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id) ?_
    intro x hx; have := hx.1; exact (by linarith : (0:ℝ) < 1 + x).ne'
  have hint : IntegrableOn (fun x : ℝ => c / (1 + x)) (Ioc 0 a) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [← intervalIntegral.integral_of_le ha]
    have h1 : (fun x : ℝ => c / (1 + x)) = fun x => c * (1 + x)⁻¹ := by
      funext x; rw [div_eq_mul_inv]
    rw [h1, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) 1]
    rw [add_zero, integral_inv_of_pos one_pos (by linarith), div_one]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have := hx.1
    exact div_nonneg hc (by linarith)

/-! ### Question 1 (lines 230–232) and its solution (lines 601–607) -/

section Doob

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℕ m0} {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem partiel2526_meas (hsub : Submartingale X 𝓕 μ) (k : ℕ) : Measurable (X k) :=
  ((hsub.1 k).mono (𝓕.le k)).measurable

theorem partiel2526_star_set_eq (S : Ω → ℝ) {x : ℝ} (hx : 0 < x) :
    {ω | x ≤ max (S ω - 1) 0} = {ω | 1 + x ≤ S ω} := by
  ext ω
  simp only [mem_ofPred_eq, le_max_iff]
  constructor
  · rintro (h | h)
    · linarith
    · linarith
  · intro h; left; linarith

/-- Lines 230–232 and 601–607 (each step of the display): for every `n`,
`E(X_n^* - 1) ≤ E((X_n^*-1)^+) = ∫_0^∞ P((X_n^*-1)^+ ≥ x) dx = ∫_0^∞ P(X_n^* ≥ 1+x) dx`,
the integrand `x ↦ P(X_n^* ≥ 1+x)` being Lebesgue integrable on `(0,∞)`. -/
theorem source_partiel2526_doblog_q1 (hsub : Submartingale X 𝓕 μ) (hpos : 0 ≤ X) (n : ℕ) :
    IntegrableOn (fun x => μ.real {ω | 1 + x ≤ partiel2526DoobStar X n ω}) (Ioi 0) ∧
    ∫ ω, (partiel2526DoobStar X n ω - 1) ∂μ ≤ ∫ ω, max (partiel2526DoobStar X n ω - 1) 0 ∂μ ∧
    ∫ ω, max (partiel2526DoobStar X n ω - 1) 0 ∂μ =
      ∫ x in Ioi 0, μ.real {ω | x ≤ max (partiel2526DoobStar X n ω - 1) 0} ∧
    ∫ x in Ioi 0, μ.real {ω | x ≤ max (partiel2526DoobStar X n ω - 1) 0} =
      ∫ x in Ioi 0, μ.real {ω | 1 + x ≤ partiel2526DoobStar X n ω} := by
  have hm := partiel2526_meas hsub
  have hS := partiel2526DoobStar_integrable hm hsub.integrable hpos n
  have hSm := partiel2526DoobStar_measurable hm n
  set S := partiel2526DoobStar X n with hSdef
  have hP : Integrable (fun ω => max (S ω - 1) 0) μ :=
    (hS.sub (integrable_const 1)).sup (integrable_const 0)
  have hPnn : 0 ≤ᵐ[μ] fun ω => max (S ω - 1) 0 := ae_of_all _ fun ω => le_max_right _ _
  have hcongr : ∫ x in Ioi 0, μ.real {ω | x ≤ max (S ω - 1) 0} =
      ∫ x in Ioi 0, μ.real {ω | 1 + x ≤ S ω} :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      rw [partiel2526_star_set_eq S hx]
  refine ⟨?_, integral_mono (hS.sub (integrable_const 1)) hP fun ω => le_max_left _ _,
    hP.integral_eq_integral_meas_le hPnn, hcongr⟩
  -- integrability of the tail function
  have hlt : ∫⁻ x in Ioi 0, μ {ω | x ≤ max (S ω - 1) 0} ≠ ∞ := by
    rw [← lintegral_eq_lintegral_meas_le μ hPnn hP.aemeasurable]
    exact (hP.lintegral_lt_top).ne
  have heq : ∫⁻ x in Ioi 0, μ {ω | x ≤ max (S ω - 1) 0} = ∫⁻ x in Ioi 0, μ {ω | 1 + x ≤ S ω} :=
    setLIntegral_congr_fun measurableSet_Ioi (fun x hx => by rw [partiel2526_star_set_eq S hx])
  have hlt' : ∫⁻ x in Ioi 0, μ {ω | 1 + x ≤ S ω} ≠ ∞ := heq ▸ hlt
  have hmeas : Measurable fun x : ℝ => μ {ω | 1 + x ≤ S ω} :=
    Antitone.measurable fun a b hab => measure_mono fun ω (h : 1 + b ≤ S ω) =>
      (show 1 + a ≤ S ω by linarith)
  exact integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hlt'

/-- The same inequality in extended form: `E(X_n^*-1) ≤ ∫_0^∞ P(X_n^* ≥ 1+x) dx`. -/
theorem partiel2526_q1_lintegral (hsub : Submartingale X 𝓕 μ) (hpos : 0 ≤ X) (n : ℕ) :
    ENNReal.ofReal (∫ ω, (partiel2526DoobStar X n ω - 1) ∂μ) ≤
      ∫⁻ x in Ioi 0, μ {ω | 1 + x ≤ partiel2526DoobStar X n ω} := by
  have hm := partiel2526_meas hsub
  have hS := partiel2526DoobStar_integrable hm hsub.integrable hpos n
  set S := partiel2526DoobStar X n with hSdef
  have hP : Integrable (fun ω => max (S ω - 1) 0) μ :=
    (hS.sub (integrable_const 1)).sup (integrable_const 0)
  have hPnn : 0 ≤ᵐ[μ] fun ω => max (S ω - 1) 0 := ae_of_all _ fun ω => le_max_right _ _
  calc ENNReal.ofReal (∫ ω, (S ω - 1) ∂μ)
      ≤ ENNReal.ofReal (∫ ω, max (S ω - 1) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal
          (integral_mono (hS.sub (integrable_const 1)) hP fun ω => le_max_left _ _)
    _ = ∫⁻ ω, ENNReal.ofReal (max (S ω - 1) 0) ∂μ := ofReal_integral_eq_lintegral_ofReal hP hPnn
    _ = ∫⁻ x in Ioi 0, μ {ω | x ≤ max (S ω - 1) 0} :=
        lintegral_eq_lintegral_meas_le μ hPnn hP.aemeasurable
    _ = ∫⁻ x in Ioi 0, μ {ω | 1 + x ≤ S ω} :=
        setLIntegral_congr_fun measurableSet_Ioi fun x hx => by
          rw [partiel2526_star_set_eq S hx]

/-! ### Question 2 (line 233) and its solution (lines 608–616) -/

/-- Doob's maximal inequality at level `1+x`:
`P(X_n^* ≥ 1+x) ≤ (1+x)^{-1} E(X_n 1_{X_n^* ≥ 1+x})`. -/
theorem partiel2526_doob_level (hsub : Submartingale X 𝓕 μ) (hpos : 0 ≤ X) (n : ℕ) {x : ℝ}
    (hx : 0 ≤ x) :
    μ {ω | 1 + x ≤ partiel2526DoobStar X n ω} ≤
      ENNReal.ofReal (1 / (1 + x)) *
        ENNReal.ofReal (∫ ω in {ω | 1 + x ≤ partiel2526DoobStar X n ω}, X n ω ∂μ) := by
  have h1x : 0 < 1 + x := by linarith
  have hmax := MeasureTheory.maximal_ineq hsub hpos (ε := Real.toNNReal (1 + x)) n
  rw [Real.coe_toNNReal _ h1x.le] at hmax
  have hcoe : ((Real.toNNReal (1 + x) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 + x) := rfl
  rw [hcoe] at hmax
  have hone : ENNReal.ofReal (1 / (1 + x)) * ENNReal.ofReal (1 + x) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ h1x.ne', ENNReal.ofReal_one]
  calc μ {ω | 1 + x ≤ partiel2526DoobStar X n ω}
      = ENNReal.ofReal (1 / (1 + x)) * (ENNReal.ofReal (1 + x) *
          μ {ω | 1 + x ≤ partiel2526DoobStar X n ω}) := by rw [← mul_assoc, hone, one_mul]
    _ ≤ _ := mul_le_mul_right hmax _

/-- Lines 608–616, each step of the display, in extended (Lebesgue-integral) form:
`E(X_n^*-1) ≤ ∫_0^∞ (1+x)^{-1} E(X_n 1_{X_n^*≥1+x}) dx = E(X_n ∫_1^{X_n^*∨1} dy/y)
 = E(X_n log(X_n^*∨1)) = E(X_n log⁺ X_n^*)`. -/
theorem source_partiel2526_doblog_q2_chain (hsub : Submartingale X 𝓕 μ) (hpos : 0 ≤ X)
    (n : ℕ) :
    ENNReal.ofReal (∫ ω, (partiel2526DoobStar X n ω - 1) ∂μ) ≤
      ∫⁻ x in Ioi 0, ENNReal.ofReal (1 / (1 + x)) *
        ENNReal.ofReal (∫ ω in {ω | 1 + x ≤ partiel2526DoobStar X n ω}, X n ω ∂μ) ∧
    ∫⁻ x in Ioi 0, ENNReal.ofReal (1 / (1 + x)) *
        ENNReal.ofReal (∫ ω in {ω | 1 + x ≤ partiel2526DoobStar X n ω}, X n ω ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (X n ω *
        ∫ y in (1 : ℝ)..max (partiel2526DoobStar X n ω) 1, 1 / y) ∂μ ∧
    ∫⁻ ω, ENNReal.ofReal (X n ω *
        ∫ y in (1 : ℝ)..max (partiel2526DoobStar X n ω) 1, 1 / y) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (X n ω * Real.log (max (partiel2526DoobStar X n ω) 1)) ∂μ ∧
    ∫⁻ ω, ENNReal.ofReal (X n ω * Real.log (max (partiel2526DoobStar X n ω) 1)) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (X n ω * log⁺ (partiel2526DoobStar X n ω)) ∂μ := by
  have hm := partiel2526_meas hsub
  have hSm := partiel2526DoobStar_measurable hm n
  set S := partiel2526DoobStar X n with hSdef
  have hSnn : ∀ ω, 0 ≤ S ω := partiel2526DoobStar_nonneg hpos n
  have hlog : ∀ ω, ∫ y in (1 : ℝ)..max (S ω) 1, 1 / y = Real.log (max (S ω) 1) := fun ω => by
    rw [integral_one_div_of_pos one_pos (lt_of_lt_of_le one_pos (le_max_right _ _)), div_one]
  have hlogp : ∀ ω, Real.log (max (S ω) 1) = log⁺ (S ω) := fun ω => by
    rw [Real.posLog_eq_log_max_one (hSnn ω), max_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (partiel2526_q1_lintegral hsub hpos n).trans ?_
    exact setLIntegral_mono' measurableSet_Ioi fun x hx =>
      partiel2526_doob_level hsub hpos n (le_of_lt hx)
  · -- Fubini–Tonelli
    let K : Ω → ℝ → ℝ≥0∞ := fun ω x =>
      if 1 + x ≤ S ω then ENNReal.ofReal (X n ω / (1 + x)) else 0
    have hK : Measurable (Function.uncurry K) := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact measurableSet_le (measurable_const.add measurable_snd) (hSm.comp measurable_fst)
      · exact ENNReal.measurable_ofReal.comp (((hm n).comp measurable_fst).div
          (measurable_const.add measurable_snd))
    have hinner : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (1 / (1 + x)) *
        ENNReal.ofReal (∫ ω in {ω | 1 + x ≤ S ω}, X n ω ∂μ) = ∫⁻ ω, K ω x ∂μ := by
      intro x hx
      have hx0 : 0 < 1 + x := by have := mem_Ioi.1 hx; linarith
      have hset : MeasurableSet {ω | 1 + x ≤ S ω} := measurableSet_le measurable_const hSm
      rw [ofReal_integral_eq_lintegral_ofReal (hsub.integrable n).integrableOn
        (ae_of_all _ fun ω => hpos n ω), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator hset]
      refine lintegral_congr fun ω => ?_
      simp only [K, Set.indicator, mem_ofPred_eq]
      split_ifs with h
      · rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
      · rfl
    have hinner2 : ∀ ω, ∫⁻ x in Ioi 0, K ω x =
        ENNReal.ofReal (X n ω * ∫ y in (1 : ℝ)..max (S ω) 1, 1 / y) := by
      intro ω
      rw [hlog]
      have hK' : ∀ x ∈ Ioi (0:ℝ), K ω x =
          (Ioc 0 (S ω - 1)).indicator (fun x => ENNReal.ofReal (X n ω / (1 + x))) x := by
        intro x hx
        simp only [K, Set.indicator, mem_Ioc]
        have := mem_Ioi.1 hx
        by_cases h : 1 + x ≤ S ω
        · rw [ite_eq_left h, ite_eq_left ⟨this, by linarith⟩]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (by linarith [h'.2]))]
      rw [setLIntegral_congr_fun measurableSet_Ioi hK', lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc]
      by_cases h1 : 1 ≤ S ω
      · rw [Set.inter_eq_left.2 Ioc_subset_Ioi_self,
          partiel2526_lintegral_Ioc_div_one_add (hpos n ω) (by linarith)]
        congr 2
        rw [max_eq_left h1]; ring_nf
      · push Not at h1
        rw [Set.Ioc_eq_empty (by linarith), Set.empty_inter, Measure.restrict_empty,
          lintegral_zero_measure, max_eq_right h1.le, Real.log_one, mul_zero, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    rw [← lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi 0)) hK.aemeasurable]
    exact lintegral_congr fun ω => hinner2 ω
  · exact lintegral_congr fun ω => by rw [hlog]
  · exact lintegral_congr fun ω => by rw [hlogp]

/-- Line 233 (extended form): `E(X_n^* - 1) ≤ E(X_n log⁺ X_n^*)` for every `n`, the right
side being the (possibly infinite) expectation of a nonnegative variable. -/
theorem source_partiel2526_doblog_q2_lintegral (hsub : Submartingale X 𝓕 μ) (hpos : 0 ≤ X)
    (n : ℕ) :
    ENNReal.ofReal (∫ ω, (partiel2526DoobStar X n ω - 1) ∂μ) ≤
      ∫⁻ ω, ENNReal.ofReal (X n ω * log⁺ (partiel2526DoobStar X n ω)) ∂μ := by
  obtain ⟨h1, h2, h3, h4⟩ := source_partiel2526_doblog_q2_chain hsub hpos n
  rw [← h4, ← h3, ← h2]; exact h1

/-- Line 233 (real form): if `X_n log⁺ X_n^*` is integrable, `E(X_n^* - 1) ≤ E(X_n log⁺ X_n^*)`. -/
theorem source_partiel2526_doblog_q2 (hsub : Submartingale X 𝓕 μ) (hpos : 0 ≤ X) (n : ℕ)
    (hI : Integrable (fun ω => X n ω * log⁺ (partiel2526DoobStar X n ω)) μ) :
    ∫ ω, (partiel2526DoobStar X n ω - 1) ∂μ ≤
      ∫ ω, X n ω * log⁺ (partiel2526DoobStar X n ω) ∂μ := by
  have hnn : 0 ≤ᵐ[μ] fun ω => X n ω * log⁺ (partiel2526DoobStar X n ω) :=
    ae_of_all _ fun ω => mul_nonneg (hpos n ω) Real.posLog_nonneg
  have h := source_partiel2526_doblog_q2_lintegral hsub hpos n
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnn] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hnn)).1 h

/-! ### Question 3 (lines 234–238) and its solution (lines 617–628) -/

theorem partiel2526_pointwise_q3 (hpos : 0 ≤ X) (n : ℕ) (ω : Ω) :
    X n ω * log⁺ (partiel2526DoobStar X n ω) =
        {ω | 1 ≤ partiel2526DoobStar X n ω}.indicator
          (fun ω => X n ω * Real.log (partiel2526DoobStar X n ω)) ω ∧
    {ω | 1 ≤ partiel2526DoobStar X n ω}.indicator
          (fun ω => X n ω * Real.log (partiel2526DoobStar X n ω)) ω ≤
      {ω | 1 ≤ partiel2526DoobStar X n ω}.indicator (fun ω => X n ω * log⁺ (X n ω)) ω +
        1 / Real.exp 1 * {ω | 1 ≤ partiel2526DoobStar X n ω}.indicator
          (fun ω => partiel2526DoobStar X n ω) ω ∧
    {ω | 1 ≤ partiel2526DoobStar X n ω}.indicator (fun ω => X n ω * log⁺ (X n ω)) ω +
        1 / Real.exp 1 * {ω | 1 ≤ partiel2526DoobStar X n ω}.indicator
          (fun ω => partiel2526DoobStar X n ω) ω ≤
      X n ω * log⁺ (X n ω) + 1 / Real.exp 1 * partiel2526DoobStar X n ω := by
  set S := partiel2526DoobStar X n
  have hSnn : 0 ≤ S ω := partiel2526DoobStar_nonneg hpos n ω
  have hXn : 0 ≤ X n ω := hpos n ω
  have hA : 0 ≤ X n ω * log⁺ (X n ω) := mul_nonneg hXn Real.posLog_nonneg
  have he : 0 < 1 / Real.exp 1 := by positivity
  by_cases h1 : 1 ≤ S ω
  · have hi : ω ∈ {ω | 1 ≤ S ω} := h1
    simp only [Set.indicator_of_mem hi]
    refine ⟨by rw [Real.posLog_eq_log (by rw [abs_of_nonneg hSnn]; exact h1)], ?_, le_rfl⟩
    have := partiel2526_mul_posLog_le hXn hSnn
    rw [Real.posLog_eq_log (by rw [abs_of_nonneg hSnn]; exact h1)] at this
    linarith [show S ω / Real.exp 1 = 1 / Real.exp 1 * S ω by ring]
  · have hi : ω ∉ {ω | 1 ≤ S ω} := h1
    simp only [Set.indicator_of_notMem hi]
    have : log⁺ (S ω) = 0 :=
      (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg hSnn]; exact (not_le.1 h1).le)
    refine ⟨by rw [this, mul_zero], by simp, ?_⟩
    have : 0 ≤ 1 / Real.exp 1 * S ω := mul_nonneg he.le hSnn
    linarith

omit [IsProbabilityMeasure μ] in
/-- Lines 617–625 (each step of the display), under the integrability of `X_n log⁺ X_n`:
`E(X_n log⁺X_n^*) = E(X_n log X_n^* 1_{X_n^*≥1})
 ≤ E(X_n log⁺X_n 1_{X_n^*≥1}) + e^{-1} E(X_n^* 1_{X_n^*≥1}) ≤ E(X_n log⁺X_n) + e^{-1} E(X_n^*)`,
all variables involved being integrable. -/
theorem source_partiel2526_doblog_q3_chain (hsub : Submartingale X 𝓕 μ) (hpos : 0 ≤ X) (n : ℕ)
    (hL : Integrable (fun ω => X n ω * log⁺ (X n ω)) μ) :
    Integrable (fun ω => X n ω * log⁺ (partiel2526DoobStar X n ω)) μ ∧
    ∫ ω, X n ω * log⁺ (partiel2526DoobStar X n ω) ∂μ =
      ∫ ω, {ω | 1 ≤ partiel2526DoobStar X n ω}.indicator
          (fun ω => X n ω * Real.log (partiel2526DoobStar X n ω)) ω ∂μ ∧
    ∫ ω, {ω | 1 ≤ partiel2526DoobStar X n ω}.indicator
          (fun ω => X n ω * Real.log (partiel2526DoobStar X n ω)) ω ∂μ ≤
      ∫ ω, {ω | 1 ≤ partiel2526DoobStar X n ω}.indicator (fun ω => X n ω * log⁺ (X n ω)) ω ∂μ +
        1 / Real.exp 1 * ∫ ω, {ω | 1 ≤ partiel2526DoobStar X n ω}.indicator
          (fun ω => partiel2526DoobStar X n ω) ω ∂μ ∧
    ∫ ω, {ω | 1 ≤ partiel2526DoobStar X n ω}.indicator (fun ω => X n ω * log⁺ (X n ω)) ω ∂μ +
        1 / Real.exp 1 * ∫ ω, {ω | 1 ≤ partiel2526DoobStar X n ω}.indicator
          (fun ω => partiel2526DoobStar X n ω) ω ∂μ ≤
      ∫ ω, X n ω * log⁺ (X n ω) ∂μ + 1 / Real.exp 1 * ∫ ω, partiel2526DoobStar X n ω ∂μ := by
  have hm := partiel2526_meas hsub
  have hS := partiel2526DoobStar_integrable hm hsub.integrable hpos n
  have hSm := partiel2526DoobStar_measurable hm n
  set S := partiel2526DoobStar X n with hSdef
  have hset : MeasurableSet {ω | 1 ≤ S ω} := measurableSet_le measurable_const hSm
  have hp := partiel2526_pointwise_q3 hpos n
  have hmeasA : Measurable fun ω => X n ω * log⁺ (S ω) :=
    (hm n).mul (partiel2526_measurable_posLog hSm)
  have hB : Integrable (fun ω => X n ω * log⁺ (X n ω) + 1 / Real.exp 1 * S ω) μ :=
    hL.add (hS.const_mul _)
  have hA : Integrable (fun ω => X n ω * log⁺ (S ω)) μ := by
    refine hB.mono' hmeasA.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpos n ω) Real.posLog_nonneg)]
    exact ((hp ω).1 ▸ (hp ω).2.1).trans (hp ω).2.2
  have hAeq : (fun ω => X n ω * log⁺ (S ω)) = fun ω => {ω | 1 ≤ S ω}.indicator
      (fun ω => X n ω * Real.log (S ω)) ω := funext fun ω => (hp ω).1
  have hA' : Integrable (fun ω => {ω | 1 ≤ S ω}.indicator
      (fun ω => X n ω * Real.log (S ω)) ω) μ := hAeq ▸ hA
  have hL1 : Integrable (fun ω => {ω | 1 ≤ S ω}.indicator (fun ω => X n ω * log⁺ (X n ω)) ω) μ :=
    hL.indicator hset
  have hS1 : Integrable (fun ω => {ω | 1 ≤ S ω}.indicator (fun ω => S ω) ω) μ :=
    hS.indicator hset
  refine ⟨hA, by rw [hAeq], ?_, ?_⟩
  · rw [← integral_const_mul, ← integral_add hL1 (hS1.const_mul _)]
    exact integral_mono hA' (hL1.add (hS1.const_mul _)) fun ω => (hp ω).2.1
  · rw [← integral_const_mul, ← integral_add hL1 (hS1.const_mul _), ← integral_const_mul,
      ← integral_add hL (hS.const_mul _)]
    exact integral_mono (hL1.add (hS1.const_mul _)) (hL.add (hS.const_mul _)) fun ω => (hp ω).2.2

/-- Lines 626–628: `E(X_n^*) - 1 ≤ E(X_n log⁺X_n) + e^{-1}E(X_n^*)`, i.e.
`(e-1)/e · E(X_n^*) ≤ 1 + E(X_n log⁺X_n)` (with `X_n log⁺ X_n` integrable). -/
theorem source_partiel2526_doblog_q3_conclusion (hsub : Submartingale X 𝓕 μ) (hpos : 0 ≤ X)
    (n : ℕ) (hL : Integrable (fun ω => X n ω * log⁺ (X n ω)) μ) :
    ∫ ω, partiel2526DoobStar X n ω ∂μ - 1 ≤
        ∫ ω, X n ω * log⁺ (X n ω) ∂μ + 1 / Real.exp 1 * ∫ ω, partiel2526DoobStar X n ω ∂μ ∧
    (Real.exp 1 - 1) / Real.exp 1 * ∫ ω, partiel2526DoobStar X n ω ∂μ ≤
        1 + ∫ ω, X n ω * log⁺ (X n ω) ∂μ := by
  have hm := partiel2526_meas hsub
  have hS := partiel2526DoobStar_integrable hm hsub.integrable hpos n
  obtain ⟨hA, h1, h2, h3⟩ := source_partiel2526_doblog_q3_chain hsub hpos n hL
  have hq2 := source_partiel2526_doblog_q2 hsub hpos n hA
  rw [integral_sub hS (integrable_const 1)] at hq2
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hq2
  have hfin : ∫ ω, partiel2526DoobStar X n ω ∂μ - 1 ≤
      ∫ ω, X n ω * log⁺ (X n ω) ∂μ + 1 / Real.exp 1 * ∫ ω, partiel2526DoobStar X n ω ∂μ := by
    linarith
  refine ⟨hfin, ?_⟩
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have : (Real.exp 1 - 1) / Real.exp 1 * ∫ ω, partiel2526DoobStar X n ω ∂μ =
      ∫ ω, partiel2526DoobStar X n ω ∂μ - 1 / Real.exp 1 * ∫ ω, partiel2526DoobStar X n ω ∂μ := by
    field_simp
  rw [this]; linarith

/-- Lines 236–238 (real form): `E(X_n^*) ≤ e/(e-1) (1 + E(X_n log⁺ X_n))` for every `n`
such that `X_n log⁺ X_n` is integrable. -/
theorem source_partiel2526_doblog_q3 (hsub : Submartingale X 𝓕 μ) (hpos : 0 ≤ X) (n : ℕ)
    (hL : Integrable (fun ω => X n ω * log⁺ (X n ω)) μ) :
    ∫ ω, partiel2526DoobStar X n ω ∂μ ≤
      Real.exp 1 / (Real.exp 1 - 1) * (1 + ∫ ω, X n ω * log⁺ (X n ω) ∂μ) := by
  have h := (source_partiel2526_doblog_q3_conclusion hsub hpos n hL).2
  have he1 : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  rw [div_mul_eq_mul_div, le_div_iff₀ he1]
  rw [div_mul_eq_mul_div, div_le_iff₀ he] at h
  linarith

/-- Lines 236–238 (extended form, no integrability assumption): with expectations of
nonnegative variables in `[0,∞]`, `E(X_n^*) ≤ e/(e-1) (1 + E(X_n log⁺ X_n))`. -/
theorem source_partiel2526_doblog_q3_lintegral (hsub : Submartingale X 𝓕 μ) (hpos : 0 ≤ X)
    (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (partiel2526DoobStar X n ω) ∂μ ≤
      ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) *
        (1 + ∫⁻ ω, ENNReal.ofReal (X n ω * log⁺ (X n ω)) ∂μ) := by
  have hm := partiel2526_meas hsub
  have hS := partiel2526DoobStar_integrable hm hsub.integrable hpos n
  have he1 : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  have hc : 0 < Real.exp 1 / (Real.exp 1 - 1) := div_pos (Real.exp_pos 1) he1
  have hnn : 0 ≤ᵐ[μ] fun ω => X n ω * log⁺ (X n ω) :=
    ae_of_all _ fun ω => mul_nonneg (hpos n ω) Real.posLog_nonneg
  have hmeas : Measurable fun ω => X n ω * log⁺ (X n ω) :=
    (hm n).mul (partiel2526_measurable_posLog (hm n))
  by_cases hfin : ∫⁻ ω, ENNReal.ofReal (X n ω * log⁺ (X n ω)) ∂μ = ∞
  · rw [hfin, add_top, ENNReal.mul_top (by simpa using hc)]
    exact le_top
  · have hL := (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hnn).1 hfin
    rw [← ofReal_integral_eq_lintegral_ofReal hL hnn,
      ← ofReal_integral_eq_lintegral_ofReal hS
        (ae_of_all _ fun ω => partiel2526DoobStar_nonneg hpos n ω),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (integral_nonneg_of_ae hnn),
      ← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (source_partiel2526_doblog_q3 hsub hpos n hL)

end Doob

end
end ProSto.Martingales
