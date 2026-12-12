import Mathlib
import ProSto.Basics.ProbabilityLpHierarchy

/-! `ch-rappels.tex` lines 109–151: the inequalities of Markov,
Cauchy–Schwarz, Hölder and Jensen on the original probability space,
including the tail-integral formulas, the Cauchy–Schwarz equality case, the
`Lp` inclusions and the strict-convexity equality case of Jensen.

Conventions. Expectations "in `[0,∞]`" are lower Lebesgue integrals `∫⁻` of
`ENNReal.ofReal` (or of `‖·‖ₑ`, which equals `ENNReal.ofReal |·|` on `ℝ`).
`‖Z‖_p` is Mathlib's `eLpNorm Z p P`, which is `E(|Z|^p)^{1/p}` for
`0 < p < ∞` and the essential supremum for `p = ∞`. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section
namespace ProSto.Basics

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Markov (lines 109–116) -/

omit [MeasurableSpace Ω] in
/-- Pointwise bound `U(r) 1_{X ≥ r} ≤ U(X)` (line 112). Only monotonicity of
`U` on `[0,∞)`, `X ≥ 0`, `U(X) ≥ 0` and `r ≥ 0` are used. -/
theorem source_markov_pointwise_indicator (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω)
    (U : ℝ → ℝ) (hU : MonotoneOn U (Ici 0)) (hUX : ∀ ω, 0 ≤ U (X ω))
    {r : ℝ} (hr : 0 < r) (ω : Ω) :
    U r * ({ω | r ≤ X ω}.indicator (fun _ => (1 : ℝ)) ω) ≤ U (X ω) := by
  by_cases h : r ≤ X ω
  · have : ω ∈ {ω | r ≤ X ω} := h
    rw [indicator_of_mem this, mul_one]
    exact hU (mem_Ici.mpr hr.le) (mem_Ici.mpr (hX ω)) h
  · have : ω ∉ {ω | r ≤ X ω} := h
    rw [indicator_of_notMem this, mul_zero]
    exact hUX ω

/-- Generalized Markov inequality `P(X ≥ r) ≤ E(U(X))/U(r)` (lines 109–114),
with `E(U(X)) ∈ [0,∞]`. Valid for any measure. -/
theorem source_markov_general (P : Measure Ω) (X : Ω → ℝ) (hXm : Measurable X)
    (hX : ∀ ω, 0 ≤ X ω) (U : ℝ → ℝ) (hU : MonotoneOn U (Ici 0))
    (hUX : ∀ ω, 0 ≤ U (X ω)) {r : ℝ} (hr : 0 < r) (hUr : 0 < U r) :
    P {ω | r ≤ X ω} ≤ (∫⁻ ω, ENNReal.ofReal (U (X ω)) ∂P) / ENNReal.ofReal (U r) := by
  have hmeas : MeasurableSet {ω | r ≤ X ω} := measurableSet_le measurable_const hXm
  have hpt : ∀ ω, ENNReal.ofReal (U r) * {ω | r ≤ X ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω ≤
      ENNReal.ofReal (U (X ω)) := by
    intro ω
    have h := source_markov_pointwise_indicator X hX U hU hUX hr ω
    by_cases hω : ω ∈ {ω | r ≤ X ω}
    · rw [indicator_of_mem hω, mul_one]
      rw [indicator_of_mem hω, mul_one] at h
      exact ENNReal.ofReal_le_ofReal h
    · rw [indicator_of_notMem hω, mul_zero]
      exact zero_le
  have hint : ENNReal.ofReal (U r) * P {ω | r ≤ X ω} ≤ ∫⁻ ω, ENNReal.ofReal (U (X ω)) ∂P := by
    calc ENNReal.ofReal (U r) * P {ω | r ≤ X ω}
        = ∫⁻ ω, ENNReal.ofReal (U r) *
            {ω | r ≤ X ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
          rw [lintegral_const_mul _ (measurable_const.indicator hmeas),
            lintegral_indicator_const hmeas, one_mul]
      _ ≤ _ := lintegral_mono hpt
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hUr).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hint

/-- Ordinary Markov inequality `P(X ≥ r) ≤ E(X)/r`, the case `U(x) = x`. -/
theorem source_markov_ordinary (P : Measure Ω) (X : Ω → ℝ) (hXm : Measurable X)
    (hX : ∀ ω, 0 ≤ X ω) {r : ℝ} (hr : 0 < r) :
    P {ω | r ≤ X ω} ≤ (∫⁻ ω, ENNReal.ofReal (X ω) ∂P) / ENNReal.ofReal r :=
  source_markov_general P X hXm hX id (monotone_id.monotoneOn _) hX hr hr

/-! ### Tail-integral formulas (lines 117–124) -/

/-- Core formula: for `U` of class `C¹` and nondecreasing on `[0,∞)`, and `X ≥ 0`,
`E(U(X) - U(0)) = ∫_0^∞ U'(t) P(X ≥ t) dt` in `[0,∞]`. No integrability
assumption. -/
theorem source_tail_integral_core (P : Measure Ω) (X : Ω → ℝ) (hXm : Measurable X)
    (hX : ∀ ω, 0 ≤ X ω) (U : ℝ → ℝ) (hU : MonotoneOn U (Ici 0)) (hC : ContDiff ℝ 1 U) :
    ∫⁻ ω, ENNReal.ofReal (U (X ω) - U 0) ∂P =
      ∫⁻ t in Ioi 0, P {ω | t ≤ X ω} * ENNReal.ofReal (deriv U t) := by
  have hd : Differentiable ℝ U := hC.differentiable one_ne_zero
  have hdc : Continuous (deriv U) := hC.continuous_deriv le_rfl
  have key := lintegral_comp_eq_lintegral_meas_le_mul P (f := X)
    (Eventually.of_forall hX) hXm.aemeasurable
    (fun t _ => hdc.intervalIntegrable 0 t)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : t ∈ Ioi 0) => by
      rw [← derivWithin_of_isOpen isOpen_Ioi ht]
      exact (hU.mono Ioi_subset_Ici_self).derivWithin_nonneg))
  rw [← key]
  congr with ω
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) (hdc.intervalIntegrable _ _)]

/-- The displayed formula `E(U(X)) = U(0) + ∫_0^∞ U'(t)P(X ≥ t)dt` in `[0,∞]`,
when `U(0) ≥ 0` (so that every term is nonnegative). -/
theorem source_tail_integral_formula (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hXm : Measurable X) (hX : ∀ ω, 0 ≤ X ω) (U : ℝ → ℝ) (hU : MonotoneOn U (Ici 0))
    (hC : ContDiff ℝ 1 U) (hU0 : 0 ≤ U 0) :
    ∫⁻ ω, ENNReal.ofReal (U (X ω)) ∂P =
      ENNReal.ofReal (U 0) + ∫⁻ t in Ioi 0, P {ω | t ≤ X ω} * ENNReal.ofReal (deriv U t) := by
  rw [← source_tail_integral_core P X hXm hX U hU hC]
  have hpt : ∀ ω, ENNReal.ofReal (U (X ω)) =
      ENNReal.ofReal (U 0) + ENNReal.ofReal (U (X ω) - U 0) := by
    intro ω
    rw [← ENNReal.ofReal_add hU0 (sub_nonneg.mpr (hU (mem_Ici.mpr le_rfl) (mem_Ici.mpr (hX ω)) (hX ω)))]
    congr 1; ring
  simp_rw [hpt]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

/-- Real-valued form of the same formula when `U(X)` is integrable (covers
`U(0) < 0`): the tail integral is finite and
`E(U(X)) = U(0) + ∫_0^∞ U'(t)P(X ≥ t)dt`. -/
theorem source_tail_integral_formula_real (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hXm : Measurable X) (hX : ∀ ω, 0 ≤ X ω) (U : ℝ → ℝ) (hU : MonotoneOn U (Ici 0))
    (hC : ContDiff ℝ 1 U) (hi : Integrable (fun ω => U (X ω)) P) :
    (∫⁻ t in Ioi 0, P {ω | t ≤ X ω} * ENNReal.ofReal (deriv U t)) < ∞ ∧
      ∫ ω, U (X ω) ∂P =
        U 0 + (∫⁻ t in Ioi 0, P {ω | t ≤ X ω} * ENNReal.ofReal (deriv U t)).toReal := by
  rw [← source_tail_integral_core P X hXm hX U hU hC]
  have hi' : Integrable (fun ω => U (X ω) - U 0) P := hi.sub (integrable_const _)
  have hnn : 0 ≤ᵐ[P] fun ω => U (X ω) - U 0 :=
    Eventually.of_forall fun ω => sub_nonneg.mpr (hU (mem_Ici.mpr le_rfl) (mem_Ici.mpr (hX ω)) (hX ω))
  refine ⟨?_, ?_⟩
  · exact (lintegral_ofReal_le_lintegral_eNorm _).trans_lt hi'.2
  · rw [← integral_eq_lintegral_of_nonneg_ae hnn hi'.1, integral_sub hi (integrable_const _)]
    simp

/-- Infinite case of the same formula (any sign of `U(0)`): `E(U(X)) = ∞` in
`[0,∞]` iff the tail integral `∫_0^∞ U'(t)P(X ≥ t)dt` is infinite. Together with
`source_tail_integral_formula_real` this covers the formula in `[0,∞]`
whenever `U(X) ≥ 0`. -/
theorem source_tail_integral_formula_top_iff (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hXm : Measurable X) (hX : ∀ ω, 0 ≤ X ω) (U : ℝ → ℝ) (hU : MonotoneOn U (Ici 0))
    (hC : ContDiff ℝ 1 U) :
    ∫⁻ ω, ENNReal.ofReal (U (X ω)) ∂P = ∞ ↔
      ∫⁻ t in Ioi 0, P {ω | t ≤ X ω} * ENNReal.ofReal (deriv U t) = ∞ := by
  rw [← source_tail_integral_core P X hXm hX U hU hC]
  have h1 : ∫⁻ ω, ENNReal.ofReal (U (X ω)) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (U (X ω) - U 0) ∂P + ENNReal.ofReal (U 0) := by
    calc ∫⁻ ω, ENNReal.ofReal (U (X ω)) ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (U (X ω) - U 0) + ENNReal.ofReal (U 0)) ∂P := by
          refine lintegral_mono fun ω => ?_
          calc ENNReal.ofReal (U (X ω)) = ENNReal.ofReal ((U (X ω) - U 0) + U 0) := by ring_nf
            _ ≤ _ := ENNReal.ofReal_add_le
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
          mul_one]
  have h2 : ∫⁻ ω, ENNReal.ofReal (U (X ω) - U 0) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (U (X ω)) ∂P + ENNReal.ofReal (-U 0) := by
    calc ∫⁻ ω, ENNReal.ofReal (U (X ω) - U 0) ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (U (X ω)) + ENNReal.ofReal (-U 0)) ∂P := by
          refine lintegral_mono fun ω => ?_
          calc ENNReal.ofReal (U (X ω) - U 0) = ENNReal.ofReal (U (X ω) + -U 0) := by ring_nf
            _ ≤ _ := ENNReal.ofReal_add_le
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
          mul_one]
  constructor
  · intro h
    rw [h, top_le_iff, ENNReal.add_eq_top] at h1
    exact h1.resolve_right ENNReal.ofReal_ne_top
  · intro h
    rw [h, top_le_iff, ENNReal.add_eq_top] at h2
    exact h2.resolve_right ENNReal.ofReal_ne_top

/-- The particular case `E(X) = ∫_0^∞ P(X ≥ t) dt` in `[0,∞]` (line 123). -/
theorem source_tail_integral_expectation (P : Measure Ω) (X : Ω → ℝ) (hXm : Measurable X)
    (hX : ∀ ω, 0 ≤ X ω) :
    ∫⁻ ω, ENNReal.ofReal (X ω) ∂P = ∫⁻ t in Ioi 0, P {ω | t ≤ X ω} :=
  lintegral_eq_lintegral_meas_le P (Eventually.of_forall hX) hXm.aemeasurable

/-- Footnote, line 121: if `P(X ∈ ℕ) = 1` then `E(X) = ∑_{n ≥ 0} P(X > n)` in
`[0,∞]`. -/
theorem source_discrete_tail_sum (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hXm : Measurable X) (hN : P (X ⁻¹' range (Nat.cast : ℕ → ℝ)) = 1) :
    ∫⁻ ω, ENNReal.ofReal (X ω) ∂P = ∑' n : ℕ, P {ω | (n : ℝ) < X ω} := by
  have hmr : MeasurableSet (X ⁻¹' range (Nat.cast : ℕ → ℝ)) :=
    hXm (countable_range _).measurableSet
  have hae : ∀ᵐ ω ∂P, ω ∈ X ⁻¹' range (Nat.cast : ℕ → ℝ) := by
    exact (ae_iff_measure_eq hmr.nullMeasurableSet).mpr (by rw [measure_univ]; exact hN)
  have hmeas : ∀ n : ℕ, MeasurableSet {ω | (n : ℝ) < X ω} :=
    fun n => measurableSet_lt measurable_const hXm
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (X ω) =
      ∑' n : ℕ, {ω | (n : ℝ) < X ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    filter_upwards [hae] with ω hω
    obtain ⟨k, hk⟩ := hω
    rw [← hk, tsum_eq_sum (s := Finset.range k)]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
      · simp
      · intro n hn
        have : n < k := Finset.mem_range.mp hn
        have : ω ∈ {ω | (n : ℝ) < X ω} := by
          change (n : ℝ) < X ω; rw [← hk]; exact_mod_cast this
        rw [indicator_of_mem this]
    · intro n hn
      have : ¬ n < k := fun h => hn (Finset.mem_range.mpr h)
      have : ω ∉ {ω | (n : ℝ) < X ω} := by
        change ¬ (n : ℝ) < X ω; rw [← hk]; exact_mod_cast this
      rw [indicator_of_notMem this]
  rw [lintegral_congr_ae hpt,
    lintegral_tsum fun n => (measurable_const.indicator (hmeas n)).aemeasurable]
  congr with n
  exact lintegral_indicator_one (hmeas n)

/-! ### Cauchy–Schwarz (lines 126–132) -/

/-- Cauchy–Schwarz in `[0,∞]`, with no integrability assumption. -/
theorem source_cauchy_schwarz_ennreal (P : Measure Ω) (X Y : Ω → ℝ)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    ∫⁻ ω, ‖X ω * Y ω‖ₑ ∂P ≤
      (∫⁻ ω, ‖X ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) *
        (∫⁻ ω, ‖Y ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    hX.eNorm hY.eNorm
  simpa only [Pi.mul_apply, eNorm_mul] using this

/-- Expansion `E((Y - tX)^2) = E(Y^2) - 2t E(XY) + t^2 E(X^2)` for `X, Y ∈ L²`. -/
theorem source_cs_quadratic (P : Measure Ω) (X Y : Ω → ℝ) (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) (t : ℝ) :
    ∫ ω, (Y ω - t * X ω) ^ 2 ∂P =
      ∫ ω, Y ω ^ 2 ∂P - 2 * t * ∫ ω, X ω * Y ω ∂P + t ^ 2 * ∫ ω, X ω ^ 2 ∂P := by
  have h1 : Integrable (fun ω => X ω ^ 2) P := hX.integrable_sq
  have h2 : Integrable (fun ω => Y ω ^ 2) P := hY.integrable_sq
  have h3 : Integrable (fun ω => X ω * Y ω) P := hX.integrable_mul hY
  have : (fun ω => (Y ω - t * X ω) ^ 2) =
      fun ω => (Y ω ^ 2 - (2 * t) * (X ω * Y ω)) + t ^ 2 * X ω ^ 2 := by
    ext ω; ring
  have hA : Integrable (fun ω => Y ω ^ 2 - 2 * t * (X ω * Y ω)) P := h2.sub (h3.const_mul _)
  have hB : Integrable (fun ω => 2 * t * (X ω * Y ω)) P := h3.const_mul _
  rw [this, integral_add hA (h1.const_mul _), integral_sub h2 hB, integral_const_mul,
    integral_const_mul]

/-- Cauchy–Schwarz for `X, Y ∈ L²`:
`|E(XY)| ≤ E(|X|^2)^{1/2} E(|Y|^2)^{1/2}` (lines 126–129). -/
theorem source_cauchy_schwarz (P : Measure Ω) (X Y : Ω → ℝ) (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) :
    |∫ ω, X ω * Y ω ∂P| ≤
      (∫ ω, |X ω| ^ 2 ∂P) ^ (1 / (2 : ℝ)) * (∫ ω, |Y ω| ^ 2 ∂P) ^ (1 / (2 : ℝ)) := by
  simp only [sq_abs, ← Real.sqrt_eq_rpow]
  set a := ∫ ω, X ω ^ 2 ∂P
  set b := ∫ ω, Y ω ^ 2 ∂P
  set c := ∫ ω, X ω * Y ω ∂P
  have ha : 0 ≤ a := integral_nonneg fun ω => sq_nonneg _
  have hb : 0 ≤ b := integral_nonneg fun ω => sq_nonneg _
  have hq : ∀ t : ℝ, 0 ≤ a * (t * t) + (-2 * c) * t + b := by
    intro t
    have := source_cs_quadratic P X Y hX hY t
    have h0 : 0 ≤ ∫ ω, (Y ω - t * X ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    rw [this] at h0
    linarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  rw [← Real.sqrt_mul ha, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith

/-- Equality case of Cauchy–Schwarz (line 131): for `X, Y ∈ L²`, equality holds
iff `X` and `Y` are collinear, i.e. `αX + βY = 0` a.s. for some `(α,β) ≠ (0,0)`. -/
theorem source_cauchy_schwarz_eq_iff (P : Measure Ω) (X Y : Ω → ℝ) (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) :
    |∫ ω, X ω * Y ω ∂P| =
        (∫ ω, |X ω| ^ 2 ∂P) ^ (1 / (2 : ℝ)) * (∫ ω, |Y ω| ^ 2 ∂P) ^ (1 / (2 : ℝ)) ↔
      ∃ α β : ℝ, (α, β) ≠ (0, 0) ∧ (fun ω => α * X ω + β * Y ω) =ᵐ[P] 0 := by
  simp only [sq_abs, ← Real.sqrt_eq_rpow]
  set a := ∫ ω, X ω ^ 2 ∂P with ha_def
  set b := ∫ ω, Y ω ^ 2 ∂P with hb_def
  set c := ∫ ω, X ω * Y ω ∂P with hc_def
  have ha : 0 ≤ a := integral_nonneg fun ω => sq_nonneg _
  have hb : 0 ≤ b := integral_nonneg fun ω => sq_nonneg _
  have hsq : ∀ {Z : Ω → ℝ}, Integrable (fun ω => Z ω ^ 2) P →
      ∫ ω, Z ω ^ 2 ∂P = 0 → Z =ᵐ[P] 0 := by
    intro Z hZ h0
    have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (Z ω)) hZ).mp h0
    filter_upwards [this] with ω hω
    simpa using hω
  constructor
  · intro heq
    have hc2 : c ^ 2 = a * b := by
      have := congrArg (· ^ 2) heq
      rw [sq_abs, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb] at this
      exact this
    rcases ha.eq_or_lt with ha0 | hapos
    · refine ⟨1, 0, by simp, ?_⟩
      have := hsq hX.integrable_sq ha0.symm
      filter_upwards [this] with ω hω
      simp [hω]
    · refine ⟨-(c / a), 1, by simp, ?_⟩
      have hint := hX.integrable_sq
      have hZ : Integrable (fun ω => (Y ω - (c / a) * X ω) ^ 2) P := by
        have : (fun ω => (Y ω - (c / a) * X ω) ^ 2) =
            fun ω => (Y ω ^ 2 - (2 * (c / a)) * (X ω * Y ω)) + (c / a) ^ 2 * X ω ^ 2 := by
          ext ω; ring
        rw [this]
        exact (hY.integrable_sq.sub ((hX.integrable_mul hY).const_mul _)).add
          (hint.const_mul _)
      have h0 : ∫ ω, (Y ω - (c / a) * X ω) ^ 2 ∂P = 0 := by
        rw [source_cs_quadratic P X Y hX hY]
        rw [← ha_def, ← hb_def, ← hc_def]
        field_simp
        nlinarith
      have := hsq hZ h0
      filter_upwards [this] with ω hω
      simp only [Pi.zero_apply] at hω ⊢
      linarith
  · rintro ⟨α, β, hne, hae⟩
    by_cases hβ : β = 0
    · have hα : α ≠ 0 := by
        intro hα; exact hne (by simp [hα, hβ])
      have hX0 : X =ᵐ[P] 0 := by
        filter_upwards [hae] with ω hω
        simp only [hβ, zero_mul, add_zero, Pi.zero_apply] at hω ⊢
        exact (mul_eq_zero.mp hω).resolve_left hα
      have ha0 : a = 0 := by
        rw [ha_def, integral_eq_zero_of_ae]
        filter_upwards [hX0] with ω hω; simp [hω]
      have hc0 : c = 0 := by
        rw [hc_def, integral_eq_zero_of_ae]
        filter_upwards [hX0] with ω hω; simp [hω]
      simp [ha0, hc0]
    · set s := -α / β
      have hYs : Y =ᵐ[P] fun ω => s * X ω := by
        filter_upwards [hae] with ω hω
        simp only [Pi.zero_apply] at hω
        simp only [s]
        field_simp
        linarith
      have hc' : c = s * a := by
        rw [hc_def, ha_def, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hYs] with ω hω
        rw [hω]; ring
      have hb' : b = s ^ 2 * a := by
        rw [hb_def, ha_def, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hYs] with ω hω
        rw [hω]; ring
      rw [← Real.sqrt_mul ha, hb', hc', ← Real.sqrt_sq_eq_abs]
      congr 1; ring

/-! ### Hölder and the `Lp` inclusions (lines 134–143) -/

/-- Hölder's inequality `‖XY‖_r ≤ ‖X‖_p ‖Y‖_q` in `[0,∞]` for exponents in
`[0,∞]` (in particular `[1,∞]`) with `1/r = 1/p + 1/q`, infinite exponents
included. -/
theorem source_holder_eLpNorm (P : Measure Ω) (X Y : Ω → ℝ)
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P) {p q r : ℝ≥0∞}
    (hpqr : 1 / r = 1 / p + 1 / q) :
    eLpNorm (fun ω => X ω * Y ω) r P ≤ eLpNorm X p P * eLpNorm Y q P := by
  have : ENNReal.HolderTriple p q r := ⟨by simpa only [one_div] using hpqr.symm⟩
  have := eLpNorm_le_eLpNorm_mul_eLpNorm (p := p) (q := q) (r := r)
    (fun x y : ℝ => x * y) 1 continuous_mul hX hY
    (Eventually.of_forall fun ω => by simp [nnNorm_mul])
  simpa using this

/-- Moment form of Hölder for finite exponents `p, q > 0` (in particular
`p, q ∈ [1,∞)`) and `1/r = 1/p + 1/q`:
`E(|XY|^r)^{1/r} ≤ E(|X|^p)^{1/p} E(|Y|^q)^{1/q}` in `[0,∞]`. For `r = 1` and
`p = q = 2` this is `source_cauchy_schwarz_ennreal`. -/
theorem source_holder_moments (P : Measure Ω) (X Y : Ω → ℝ)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpqr : 1 / r = 1 / p + 1 / q) :
    (∫⁻ ω, ‖X ω * Y ω‖ₑ ^ r ∂P) ^ (1 / r) ≤
      (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) ^ (1 / p) * (∫⁻ ω, ‖Y ω‖ₑ ^ q ∂P) ^ (1 / q) := by
  have hr1 : 0 < 1 / r := by rw [hpqr]; positivity
  have hr : 0 < r := one_div_pos.mp hr1
  have hrp : r < p := by
    have : 1 / p < 1 / r := by rw [hpqr]; linarith [one_div_pos.mpr hq]
    exact (one_div_lt_one_div hp hr).mp this
  have hpqr' : Real.HolderTriple p q r :=
    ⟨by simpa only [one_div] using hpqr.symm, hp, hq⟩
  have := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hpqr' P hX.eNorm hY.eNorm
  simpa only [Pi.mul_apply, eNorm_mul] using this

/-- Product integrability from Hölder: `X ∈ L^p`, `Y ∈ L^q`,
`1/r = 1/p + 1/q` give `XY ∈ L^r` (infinite exponents allowed). -/
theorem source_holder_product_memLp (P : Measure Ω) (X Y : Ω → ℝ) {p q r : ℝ≥0∞}
    (hpqr : 1 / r = 1 / p + 1 / q) (hX : MemLp X p P) (hY : MemLp Y q P) :
    MemLp (fun ω => X ω * Y ω) r P := by
  have : ENNReal.HolderTriple p q r := ⟨by simpa only [one_div] using hpqr.symm⟩
  exact hX.mul hY

/-- Lines 141–143: on the probability space constants are in every `L^p`,
`L^{p₂} ⊂ L^{p₁}` for `p₁ ≤ p₂`, and `L^∞ ⊂ L² ⊂ L¹`. -/
theorem source_probability_Lp_inclusions (P : Measure Ω) [IsProbabilityMeasure P] :
    (∀ (p : ℝ≥0∞) (c : ℝ), MemLp (fun _ : Ω => c) p P) ∧
      (∀ (X : Ω → ℝ) {p₁ p₂ : ℝ≥0∞}, p₁ ≤ p₂ → MemLp X p₂ P → MemLp X p₁ P) ∧
      (∀ X : Ω → ℝ, MemLp X ∞ P → MemLp X 2 P) ∧
      (∀ X : Ω → ℝ, MemLp X 2 P → MemLp X 1 P) := by
  refine ⟨fun p c => rappels_probability_Lp_constants P p c,
    fun X _ _ h hX => rappels_probability_Lp_embedding P X h hX,
    fun X hX => rappels_probability_Lp_embedding P X le_top hX,
    fun X hX => rappels_probability_Lp_embedding P X (by norm_num) hX⟩

/-! ### Jensen (lines 145–151) -/

/-- Jensen's inequality for a convex `U : E → ℝ` on a finite-dimensional real
normed space (e.g. `ℝ^d = EuclideanSpace ℝ (Fin d)`), `X ∈ L¹`, `U(X) ∈ L¹`. -/
theorem source_jensen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : E → ℝ) (hU : ConvexOn ℝ univ U)
    (X : Ω → E) (hX : Integrable X P) (hUX : Integrable (fun ω => U (X ω)) P) :
    U (∫ ω, X ω ∂P) ≤ ∫ ω, U (X ω) ∂P := by
  have hc : ContinuousOn U univ := by
    simpa [interior_univ] using hU.continuousOn_interior
  exact hU.map_integral_le hc isClosed_univ (Eventually.of_forall fun _ => mem_univ _) hX hUX

/-- The literal `ℝ^d` instance of `source_jensen`. -/
theorem source_jensen_euclidean {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ConvexOn ℝ univ U)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (hX : Integrable X P)
    (hUX : Integrable (fun ω => U (X ω)) P) :
    U (∫ ω, X ω ∂P) ≤ ∫ ω, U (X ω) ∂P :=
  source_jensen P U hU X hX hUX

/-- Equality case (line 150): for strictly convex `U`, equality in Jensen holds
iff `X` is a.s. deterministic. -/
theorem source_jensen_eq_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : E → ℝ) (hU : StrictConvexOn ℝ univ U)
    (X : Ω → E) (hX : Integrable X P) (hUX : Integrable (fun ω => U (X ω)) P) :
    U (∫ ω, X ω ∂P) = ∫ ω, U (X ω) ∂P ↔ ∃ c : E, X =ᵐ[P] fun _ => c := by
  constructor
  · intro heq
    have hc : ContinuousOn U univ := by
      simpa [interior_univ] using hU.convexOn.continuousOn_interior
    rcases hU.ae_eq_const_or_map_average_lt hc isClosed_univ
        (Eventually.of_forall fun _ => mem_univ _) hX hUX with h | h
    · exact ⟨_, h⟩
    · simp only [average_eq_integral] at h
      exact absurd heq h.ne
  · rintro ⟨c, hc⟩
    have h1 : ∫ ω, X ω ∂P = c := by
      rw [integral_congr_ae hc]; simp
    have h2 : ∫ ω, U (X ω) ∂P = U c := by
      have : (fun ω => U (X ω)) =ᵐ[P] fun _ => U c := hc.fun_comp U
      rw [integral_congr_ae this]; simp
    rw [h1, h2]

/-- Example (line 151): `x ↦ |x|^p` is strictly convex on `ℝ` for `p > 1`. -/
theorem source_jensen_example_abs_rpow {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ univ fun x : ℝ => |x| ^ p := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  by_cases h : |x| = |y|
  · have hyx : y = -x := by
      rcases abs_eq_abs.mp h with h' | h'
      · exact absurd h' hxy
      · linarith
    have hx0 : 0 < |x| := by
      rw [abs_pos]; rintro rfl; apply hxy; simp [hyx]
    have hlt : |a * x + b * y| < |x| := by
      rw [hyx, show a * x + b * -x = (a - b) * x by ring, abs_mul]
      have : |a - b| < 1 := by rw [abs_sub_lt_iff]; constructor <;> linarith
      nlinarith
    rw [← h, ← add_mul, hab, one_mul]
    exact Real.rpow_lt_rpow (abs_nonneg _) hlt hp0
  · calc |a * x + b * y| ^ p ≤ (a * |x| + b * |y|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) htri hp0.le
      _ < a * |x| ^ p + b * |y| ^ p := by
          have := (strictConvexOn_rpow hp).2 (mem_Ici.mpr (abs_nonneg x))
            (mem_Ici.mpr (abs_nonneg y)) h ha hb hab
          simpa only [smul_eq_mul] using this

/-- Example (line 151): `x ↦ e^{cx}` is strictly convex on `ℝ` for `c ≠ 0`. -/
theorem source_jensen_example_exp {c : ℝ} (hc : c ≠ 0) :
    StrictConvexOn ℝ univ fun x : ℝ => Real.exp (c * x) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hne : c * x ≠ c * y := fun h => hxy (mul_left_cancel₀ hc h)
  have := strictConvexOn_exp.2 (mem_univ (c * x)) (mem_univ (c * y)) hne ha hb hab
  simp only [smul_eq_mul] at this ⊢
  rw [show c * (a * x + b * y) = a * (c * x) + b * (c * y) by ring]
  exact this

end ProSto.Basics
