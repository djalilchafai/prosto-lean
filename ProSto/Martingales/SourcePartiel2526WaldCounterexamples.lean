import ProSto.Martingales.SourcePartiel2526Wald
import ProSto.Martingales.SourceGamblerRuinExitTime
import Mathlib.Probability.Distributions.Geometric

/-!
# Partiel 2025/2026, exercise 3: slips in the written solution of Wald's formulas

Source: `partiel-prosto-2025-2026.tex`, solution lines 515–521, 544–553 and
577–587. Four printed statements are false as written:

* lines 518–520: `M²_{n∧T} = ∑_{k=0}^n M_k² 1_{T=k} + M_n 1_{T>n}` (the last term
  should be `M_n² 1_{T>n}`), and the bound `≤ ∑_{k=1}^n M_k² + M_n²` (the sum must
  start at `k = 0`);
* lines 544–553: the conditional increments are not squared, so the displayed
  sums vanish and cannot equal `⟨M^T⟩_n`, `⟨M⟩_{T∧n}` (and with squares the
  indicator must be `1_{T≥k}`, not `1_{T≤k-1}`);
* lines 582–583: `(M^T)² - M_0² - ⟨M⟩^T` is a martingale but not square-integrable
  in general;
* lines 583–584: its `L¹` limit is `M_T² - M_0² - ⟨M⟩_T`, not `M_T² - ⟨M⟩_T`.

Each slip gets a labelled counterexample on an explicit probability space
(`ℕ` with the geometric law of parameter `1/2`), using the one-step model
`ℱ_0 = {∅, Ω}`, `ℱ_n = 𝒫(ℕ)` for `n ≥ 1`, `M_0 = E(Y)`, `M_n = Y` for `n ≥ 1`;
the corrected statements are proved in `SourcePartiel2526Wald` (and below for
the bracket display).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
namespace ProSto.Martingales

/-! ## The one-step model -/

/-- `ℱ_0 = ⊥`, `ℱ_n = mΩ` for `n ≥ 1`. -/
def partiel2526OneStepFiltration {Ω : Type*} (mΩ : MeasurableSpace Ω) : Filtration ℕ mΩ where
  seq n := if n = 0 then ⊥ else mΩ
  mono' i j hij := by
    show (if i = 0 then ⊥ else mΩ) ≤ (if j = 0 then ⊥ else mΩ)
    split_ifs with h1 h2
    · exact le_rfl
    · exact bot_le
    · exact absurd hij (by omega)
    · exact le_rfl
  le' n := by
    show (if n = 0 then ⊥ else mΩ) ≤ mΩ
    split_ifs
    · exact bot_le
    · exact le_rfl

/-- `M_0 = E(Y)`, `M_n = Y` for `n ≥ 1`. -/
def partiel2526OneStepProcess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ)
    (n : ℕ) : Ω → ℝ :=
  if n = 0 then fun _ => ∫ ω, Y ω ∂μ else Y

section OneStep

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem partiel2526_oneStep_F0 : (partiel2526OneStepFiltration mΩ) 0 = ⊥ := by
  show (if (0 : ℕ) = 0 then ⊥ else mΩ) = ⊥
  simp

theorem partiel2526_oneStep_Fs {n : ℕ} (hn : n ≠ 0) : (partiel2526OneStepFiltration mΩ) n = mΩ := by
  show (if n = 0 then ⊥ else mΩ) = mΩ
  simp [hn]

theorem partiel2526_oneStep_P0 (Y : Ω → ℝ) :
    partiel2526OneStepProcess μ Y 0 = fun _ => ∫ ω, Y ω ∂μ := by
  simp [partiel2526OneStepProcess]

theorem partiel2526_oneStep_Ps (Y : Ω → ℝ) {n : ℕ} (hn : n ≠ 0) :
    partiel2526OneStepProcess μ Y n = Y := by
  simp [partiel2526OneStepProcess, hn]

theorem partiel2526_oneStep_martingale (Y : Ω → ℝ) (hY : StronglyMeasurable Y)
    (hYi : Integrable Y μ) :
    Martingale (partiel2526OneStepProcess μ Y) (partiel2526OneStepFiltration mΩ) μ := by
  have hint : ∀ n, ∫ ω, partiel2526OneStepProcess μ Y n ω ∂μ = ∫ ω, Y ω ∂μ := by
    intro n
    by_cases hn : n = 0
    · subst hn; rw [partiel2526_oneStep_P0]; simp
    · rw [partiel2526_oneStep_Ps μ Y hn]
  refine ⟨fun n => ?_, fun i j hij => ?_⟩
  · by_cases hn : n = 0
    · subst hn; rw [partiel2526_oneStep_P0]; exact stronglyMeasurable_const
    · rw [partiel2526_oneStep_Ps μ Y hn, partiel2526_oneStep_Fs hn]; exact hY
  · by_cases hi : i = 0
    · subst hi
      rw [partiel2526_oneStep_F0, condExp_bot, hint j, partiel2526_oneStep_P0]
    · have hj : j ≠ 0 := by omega
      rw [partiel2526_oneStep_Fs hi, partiel2526_oneStep_Ps μ Y hj,
        partiel2526_oneStep_Ps μ Y hi, condExp_of_stronglyMeasurable le_rfl hY hYi]

theorem partiel2526_oneStep_memLp (Y : Ω → ℝ) (hY : MemLp Y 2 μ) (n : ℕ) :
    MemLp (partiel2526OneStepProcess μ Y n) 2 μ := by
  by_cases hn : n = 0
  · subst hn; rw [partiel2526_oneStep_P0]; exact memLp_const _
  · rw [partiel2526_oneStep_Ps μ Y hn]; exact hY

/-- The first bracket increment of the one-step model is the constant
`E((Y - E Y)²)`. -/
theorem partiel2526_oneStep_increment0 (Y : Ω → ℝ) :
    obliqueBracketIncrement (partiel2526OneStepFiltration mΩ) μ
        (partiel2526OneStepProcess μ Y) 0 =
      fun _ => ∫ ω, (Y ω - ∫ ω', Y ω' ∂μ) ^ 2 ∂μ := by
  unfold obliqueBracketIncrement
  rw [partiel2526_oneStep_F0, condExp_bot, partiel2526_oneStep_P0,
    partiel2526_oneStep_Ps μ Y (by norm_num : (0 + 1 : ℕ) ≠ 0)]

/-- With `T ≡ 1`, the stopped process agrees with the process at times `0, 1`. -/
theorem partiel2526_stopped_one (X : ℕ → Ω → ℝ) {n : ℕ} (hn : n ≤ 1) :
    stoppedProcess X (fun _ => (1 : WithTop ℕ)) n = X n := by
  funext ω
  exact stoppedProcess_eq_of_le (u := X) (i := n)
    ((WithTop.coe_le_coe.mpr hn).trans_eq WithTop.coe_one)

end OneStep

theorem partiel2526_ae_const_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : ℝ} (h : (fun _ : Ω => a) =ᵐ[μ] fun _ => b) : a = b := by
  obtain ⟨ω, hω⟩ := h.exists
  exact hω

/-! ## The concrete probability space: `ℕ` with the geometric law of parameter `1/2` -/

/-- The parameter `1/2`. -/
def partiel2526Half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The geometric law of parameter `1/2` on `ℕ`. -/
abbrev partiel2526Geom : Measure ℕ := geometricMeasure partiel2526Half

theorem partiel2526Half_ne_zero : partiel2526Half ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  simp [partiel2526Half] at this

theorem partiel2526_geom_atom (n : ℕ) : partiel2526Geom {n} ≠ 0 := by
  rw [geometricMeasure_singleton partiel2526Half_ne_zero]
  refine (ENNReal.ofReal_pos.mpr ?_).ne'
  have : ((partiel2526Half : unitInterval) : ℝ) = 1 / 2 := rfl
  rw [this]; positivity

theorem partiel2526_geom_integral_pos {f : ℕ → ℝ} (hf : 0 ≤ f) (hfi : Integrable f partiel2526Geom)
    {n : ℕ} (hn : f n ≠ 0) : 0 < ∫ k, f k ∂partiel2526Geom := by
  rw [integral_pos_iff_support_of_nonneg hf hfi]
  refine lt_of_lt_of_le (pos_iff_ne_zero.mpr (partiel2526_geom_atom n)) (measure_mono ?_)
  intro k hk
  rw [Set.mem_singleton_iff] at hk
  subst hk
  exact hn

theorem partiel2526_geom_ae_point {P : ℕ → Prop} (h : ∀ᵐ k ∂partiel2526Geom, P k) (n : ℕ) :
    P n := by
  by_contra hn
  apply partiel2526_geom_atom n
  exact measure_mono_null (fun k hk => by rw [Set.mem_singleton_iff] at hk; subst hk; exact hn)
    (ae_iff.mp h)

/-- `Y₁(n) = n`, square-integrable, with `E(Y₁) > 0` and `Var(Y₁) > 0`. -/
def partiel2526Y1 (n : ℕ) : ℝ := n

theorem partiel2526Y1_memLp : MemLp partiel2526Y1 2 partiel2526Geom :=
  source_geometric_nat_memLp_two partiel2526Half (by norm_num [partiel2526Half])

theorem partiel2526Y1_mean_pos : 0 < ∫ k, partiel2526Y1 k ∂partiel2526Geom :=
  partiel2526_geom_integral_pos (fun k => by simp [partiel2526Y1])
    (partiel2526Y1_memLp.integrable one_le_two) (n := 1) (by simp [partiel2526Y1])

theorem partiel2526Y1_var_pos :
    0 < ∫ k, (partiel2526Y1 k - ∫ j, partiel2526Y1 j ∂partiel2526Geom) ^ 2 ∂partiel2526Geom := by
  refine partiel2526_geom_integral_pos (fun k => sq_nonneg _)
    ((partiel2526Y1_memLp.sub (memLp_const _)).integrable_sq) (n := 0) ?_
  simp only [partiel2526Y1, Nat.cast_zero, zero_sub, even_two, Even.neg_pow]
  exact pow_ne_zero 2 partiel2526Y1_mean_pos.ne'

/-- `Y₂(n) = (√2)^{n/2}`: square-integrable, but `Y₂² ∉ L²`. -/
def partiel2526Y2 (n : ℕ) : ℝ := Real.sqrt (Real.sqrt 2 ^ n)

theorem partiel2526Y2_sq (n : ℕ) : partiel2526Y2 n ^ 2 = Real.sqrt 2 ^ n :=
  Real.sq_sqrt (by positivity)

theorem partiel2526_geom_integrable_iff (f : ℕ → ℝ) :
    Integrable f partiel2526Geom ↔ Summable (fun n => (1 / 2 : ℝ) ^ n * (1 / 2) * ‖f n‖) := by
  rw [integrable_geometricMeasure_iff partiel2526Half_ne_zero]
  have : ((partiel2526Half : unitInterval) : ℝ) = 1 / 2 := rfl
  rw [this]; norm_num

theorem partiel2526Y2_memLp : MemLp partiel2526Y2 2 partiel2526Geom := by
  rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable,
    partiel2526_geom_integrable_iff]
  have hlt : Real.sqrt 2 / 2 < 1 := by
    rw [div_lt_one (by norm_num)]
    calc Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ((summable_geometric_of_lt_one (by positivity) hlt).mul_left (1 / 2)).congr fun n => ?_
  rw [partiel2526Y2_sq, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow, one_div_pow]
  field_simp

theorem partiel2526Y2_sq_not_memLp :
    ¬ MemLp (fun n => partiel2526Y2 n ^ 2) 2 partiel2526Geom := by
  rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable,
    partiel2526_geom_integrable_iff]
  intro hs
  have hc : (fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 / 2) * ‖(partiel2526Y2 n ^ 2) ^ 2‖) =
      fun _ => (1 / 2 : ℝ) := by
    funext n
    rw [partiel2526Y2_sq, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← pow_mul,
      mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_comm, ← mul_assoc,
      ← mul_pow]
    norm_num
  rw [hc, summable_const_iff] at hs
  norm_num at hs

/-! ## Counterexamples -/

/-- Lines 518–519, first slip: the printed identity
`M²_{n∧T} = ∑_{k=0}^n M_k² 1_{T=k} + M_n 1_{T>n}` fails for the constant
martingale `M ≡ 2`, `T ≡ 1`, `n = 0` (`4 ≠ 2`). -/
theorem source_partiel2526_wald_printed_stopped_square_counterexample :
    let ℱ := partiel2526OneStepFiltration (inferInstance : MeasurableSpace ℕ)
    let M : ℕ → ℕ → ℝ := fun _ _ => 2
    let T : ℕ → WithTop ℕ := fun _ => 1
    Martingale M ℱ partiel2526Geom ∧ (∀ n, MemLp (M n) 2 partiel2526Geom) ∧
    IsStoppingTime ℱ T ∧
    ¬ (∀ n ω, stoppedProcess M T n ω ^ 2 =
      ∑ k ∈ Finset.range (n + 1), (if T ω = (k : WithTop ℕ) then M k ω ^ 2 else 0) +
        (if (n : WithTop ℕ) < T ω then M n ω else 0)) := by
  intro ℱ M T
  refine ⟨martingale_const ℱ _ 2, fun _ => memLp_const _, isStoppingTime_const ℱ 1, ?_⟩
  intro h
  have h0 := h 0 0
  simp only [M, T, stoppedProcess] at h0
  norm_num at h0

/-- Lines 519–520, second slip: even with `M²_{n∧T}` on the left, the bound
`M²_{n∧T} ≤ ∑_{k=1}^n M_k² + M_n²` fails with positive probability: one-step
model with `Y(k) = k`, `T ≡ 0`, `n = 1`, at the atom `ω = 0`
(`E(Y)² > 0 = Y(0)² + Y(0)²`). -/
theorem source_partiel2526_wald_printed_bound_counterexample :
    let ℱ := partiel2526OneStepFiltration (inferInstance : MeasurableSpace ℕ)
    let M := partiel2526OneStepProcess partiel2526Geom partiel2526Y1
    let T : ℕ → WithTop ℕ := fun _ => 0
    Martingale M ℱ partiel2526Geom ∧ (∀ n, MemLp (M n) 2 partiel2526Geom) ∧
    IsStoppingTime ℱ T ∧
    partiel2526Geom {ω | ¬ (stoppedProcess M T 1 ω ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 1, M k ω ^ 2 + M 1 ω ^ 2)} ≠ 0 := by
  intro ℱ M T
  refine ⟨partiel2526_oneStep_martingale _ _ (measurable_of_countable _).stronglyMeasurable
      (partiel2526Y1_memLp.integrable one_le_two),
    partiel2526_oneStep_memLp _ _ partiel2526Y1_memLp, isStoppingTime_const ℱ 0, ?_⟩
  refine fun h0 => partiel2526_geom_atom 0 (measure_mono_null ?_ h0)
  intro ω hω
  rw [Set.mem_singleton_iff] at hω
  subst hω
  simp only [Set.mem_ofPred_eq, not_le]
  have hs : stoppedProcess M T 1 0 = M 0 0 :=
    (stoppedProcess_eq_of_ge (u := M) (i := 1) (by simp [T])).trans (by simp [stoppedValue, T])
  rw [hs]
  simp only [M, partiel2526_oneStep_P0, Finset.Icc_self, Finset.sum_singleton,
    partiel2526_oneStep_Ps _ _ (one_ne_zero), partiel2526Y1, Nat.cast_zero]
  norm_num
  exact pow_pos partiel2526Y1_mean_pos 2

/-- Lines 544–553: the printed bracket display (without squares) is false. In
the one-step model with `Y(k) = k` and `T ≡ 1`: `⟨M^T⟩_1 = Var(Y) > 0`, whereas
`∑_{k=1}^{1} E(M_{T∧k} - M_{T∧(k-1)} | ℱ_{k-1}) = 0` and
`∑_{k=1}^{T∧1} E(M_k - M_{k-1} | ℱ_{k-1}) = 0 ≠ ⟨M⟩_{T∧1}`; moreover the squared
identity with the printed indicator `1_{T≤k-1}` also fails at `k = 1`. -/
theorem source_partiel2526_wald_printed_bracket_counterexample :
    let ℱ := partiel2526OneStepFiltration (inferInstance : MeasurableSpace ℕ)
    let M := partiel2526OneStepProcess partiel2526Geom partiel2526Y1
    let T : ℕ → WithTop ℕ := fun _ => 1
    Martingale M ℱ partiel2526Geom ∧ (∀ n, MemLp (M n) 2 partiel2526Geom) ∧
    IsStoppingTime ℱ T ∧
    ¬ (obliqueBracket ℱ partiel2526Geom (stoppedProcess M T) 1 =ᵐ[partiel2526Geom]
      ∑ k ∈ Finset.range 1, partiel2526Geom[fun ω => stoppedProcess M T (k + 1) ω -
        stoppedProcess M T k ω | ℱ k]) ∧
    ¬ (∑ k ∈ Finset.range 1, {ω | (k : WithTop ℕ) < T ω}.indicator
        (partiel2526Geom[fun ω => M (k + 1) ω - M k ω | ℱ k]) =ᵐ[partiel2526Geom]
      stoppedProcess (obliqueBracket ℱ partiel2526Geom M) T 1) ∧
    ¬ (obliqueBracketIncrement ℱ partiel2526Geom (stoppedProcess M T) 0 =ᵐ[partiel2526Geom]
      {ω | T ω ≤ (0 : WithTop ℕ)}.indicator (obliqueBracketIncrement ℱ partiel2526Geom M 0)) := by
  intro ℱ M T
  have hMm : Martingale M ℱ partiel2526Geom :=
    partiel2526_oneStep_martingale _ _ (measurable_of_countable _).stronglyMeasurable
      (partiel2526Y1_memLp.integrable one_le_two)
  refine ⟨hMm, partiel2526_oneStep_memLp _ _ partiel2526Y1_memLp, isStoppingTime_const ℱ 1,
    ?_, ?_, ?_⟩
  all_goals
    have hS0 : stoppedProcess M T 0 = M 0 := partiel2526_stopped_one M (by norm_num)
    have hS1 : stoppedProcess M T 1 = M 1 := partiel2526_stopped_one M le_rfl
    have hinc := partiel2526_oneStep_increment0 partiel2526Geom partiel2526Y1
    have hv := partiel2526Y1_var_pos
    have hzero : partiel2526Geom[fun ω => M (0 + 1) ω - M 0 ω | ℱ 0] =
        fun _ => (0 : ℝ) := by
      rw [partiel2526_oneStep_F0, condExp_bot]
      funext ω
      simp only [M, partiel2526_oneStep_P0, partiel2526_oneStep_Ps _ _ (by norm_num : (0 + 1 : ℕ) ≠ 0)]
      rw [integral_sub (partiel2526Y1_memLp.integrable one_le_two) (integrable_const _)]
      simp
  · intro h
    have hb : obliqueBracket ℱ partiel2526Geom (stoppedProcess M T) 1 =
        obliqueBracketIncrement ℱ partiel2526Geom M 0 := by
      simp only [obliqueBracket, Finset.sum_range_one, obliqueBracketIncrement, zero_add, hS0, hS1]
    have hr : (∑ k ∈ Finset.range 1, partiel2526Geom[fun ω => stoppedProcess M T (k + 1) ω -
        stoppedProcess M T k ω | ℱ k]) = fun _ => (0 : ℝ) := by
      simp only [Finset.sum_range_one, zero_add, hS0, hS1]
      exact hzero
    rw [hb, hinc, hr] at h
    exact hv.ne' (partiel2526_ae_const_eq h)
  · intro h
    have hb : stoppedProcess (obliqueBracket ℱ partiel2526Geom M) T 1 =
        obliqueBracketIncrement ℱ partiel2526Geom M 0 := by
      rw [partiel2526_stopped_one _ le_rfl]
      simp only [obliqueBracket, Finset.sum_range_one]
    have hr : (∑ k ∈ Finset.range 1, {ω | (k : WithTop ℕ) < T ω}.indicator
        (partiel2526Geom[fun ω => M (k + 1) ω - M k ω | ℱ k])) = fun _ => (0 : ℝ) := by
      simp only [Finset.sum_range_one, hzero]
      funext ω
      simp [Set.indicator]
    rw [hb, hinc, hr] at h
    exact hv.ne' (partiel2526_ae_const_eq h).symm
  · intro h
    have hb : obliqueBracketIncrement ℱ partiel2526Geom (stoppedProcess M T) 0 =
        obliqueBracketIncrement ℱ partiel2526Geom M 0 := by
      simp only [obliqueBracketIncrement, zero_add, hS0, hS1]
    have hr : {ω | T ω ≤ (0 : WithTop ℕ)}.indicator
        (obliqueBracketIncrement ℱ partiel2526Geom M 0) = fun _ => (0 : ℝ) := by
      funext ω
      simp [Set.indicator, T]
    rw [hb, hr, hinc] at h
    exact hv.ne' (partiel2526_ae_const_eq h)

/-- Lines 582–583: `(M^T)² - M_0² - ⟨M⟩^T` need not be square-integrable, even
when `T < ∞` and `⟨M⟩_T ∈ L¹`: one-step model with `Y = Y₂ ∈ L² ∖ L⁴`, `T ≡ 1`,
at time `1`. (It is always an integrable martingale:
`source_partiel2526_wald_formulas_proof`.) -/
theorem source_partiel2526_wald_compensated_square_not_L2 :
    let ℱ := partiel2526OneStepFiltration (inferInstance : MeasurableSpace ℕ)
    let M := partiel2526OneStepProcess partiel2526Geom partiel2526Y2
    let T : ℕ → WithTop ℕ := fun _ => 1
    Martingale M ℱ partiel2526Geom ∧ (∀ n, MemLp (M n) 2 partiel2526Geom) ∧
    IsStoppingTime ℱ T ∧ (∀ᵐ ω ∂partiel2526Geom, T ω ≠ ⊤) ∧
    Integrable (stoppedValue (obliqueBracket ℱ partiel2526Geom M) T) partiel2526Geom ∧
    ¬ MemLp (fun ω => stoppedProcess M T 1 ω ^ 2 - M 0 ω ^ 2 -
      stoppedProcess (obliqueBracket ℱ partiel2526Geom M) T 1 ω) 2 partiel2526Geom := by
  intro ℱ M T
  have hinc := partiel2526_oneStep_increment0 partiel2526Geom partiel2526Y2
  have hB1 : obliqueBracket ℱ partiel2526Geom M 1 =
      fun _ => ∫ ω, (partiel2526Y2 ω - ∫ ω', partiel2526Y2 ω' ∂partiel2526Geom) ^ 2
        ∂partiel2526Geom := by
    simp only [obliqueBracket, Finset.sum_range_one]
    exact hinc
  refine ⟨partiel2526_oneStep_martingale _ _ (measurable_of_countable _).stronglyMeasurable
      (partiel2526Y2_memLp.integrable one_le_two),
    partiel2526_oneStep_memLp _ _ partiel2526Y2_memLp, isStoppingTime_const ℱ 1,
    ae_of_all _ fun _ => WithTop.coe_ne_top, ?_, ?_⟩
  · have : stoppedValue (obliqueBracket ℱ partiel2526Geom M) T =
        obliqueBracket ℱ partiel2526Geom M 1 := rfl
    rw [this, hB1]; exact integrable_const _
  · intro h
    apply partiel2526Y2_sq_not_memLp
    rw [partiel2526_stopped_one _ le_rfl, partiel2526_stopped_one _ le_rfl, hB1] at h
    have h2 := h.add (memLp_const ((∫ ω, partiel2526Y2 ω ∂partiel2526Geom) ^ 2 +
      ∫ ω, (partiel2526Y2 ω - ∫ ω', partiel2526Y2 ω' ∂partiel2526Geom) ^ 2 ∂partiel2526Geom))
    convert h2 using 1
    funext ω
    simp only [Pi.add_apply, M, partiel2526_oneStep_P0, partiel2526_oneStep_Ps _ _ one_ne_zero]
    ring

/-- Lines 583–584: the `L¹` limit of `(M^T)² - M_0² - ⟨M⟩^T` is
`M_T² - M_0² - ⟨M⟩_T`, not the printed `M_T² - ⟨M⟩_T`: for the constant
martingale `M ≡ 1` and `T ≡ 0` (finite, `⟨M⟩_T = 0 ∈ L¹`), the process is
identically `0` while the printed limit is identically `1`. -/
theorem source_partiel2526_wald_square_limit_missing_initial :
    let ℱ := partiel2526OneStepFiltration (inferInstance : MeasurableSpace ℕ)
    let M : ℕ → ℕ → ℝ := fun _ _ => 1
    let T : ℕ → WithTop ℕ := fun _ => 0
    Martingale M ℱ partiel2526Geom ∧ (∀ n, MemLp (M n) 2 partiel2526Geom) ∧
    IsStoppingTime ℱ T ∧ (∀ᵐ ω ∂partiel2526Geom, T ω ≠ ⊤) ∧
    Integrable (stoppedValue (obliqueBracket ℱ partiel2526Geom M) T) partiel2526Geom ∧
    ¬ Tendsto (fun n => eLpNorm (fun ω =>
      (stoppedProcess M T n ω ^ 2 - M 0 ω ^ 2 -
        stoppedProcess (obliqueBracket ℱ partiel2526Geom M) T n ω) -
      (stoppedValue M T ω ^ 2 - stoppedValue (obliqueBracket ℱ partiel2526Geom M) T ω)) 1
        partiel2526Geom) atTop (𝓝 0) := by
  intro ℱ M T
  have hB0 : stoppedValue (obliqueBracket ℱ partiel2526Geom M) T = 0 := by
    funext ω; simp [stoppedValue, T, obliqueBracket]
  have hBn : ∀ n, stoppedProcess (obliqueBracket ℱ partiel2526Geom M) T n = 0 := fun n => by
    funext ω
    rw [stoppedProcess_eq_of_ge (u := obliqueBracket ℱ partiel2526Geom M) (i := n) (by simp [T])]
    exact congrFun hB0 ω
  refine ⟨martingale_const ℱ _ 1, fun _ => memLp_const _, isStoppingTime_const ℱ 0,
    ae_of_all _ fun _ => WithTop.coe_ne_top, by rw [hB0]; exact integrable_zero _ _ _, ?_⟩
  have hc : ∀ n, eLpNorm (fun ω =>
      (stoppedProcess M T n ω ^ 2 - M 0 ω ^ 2 -
        stoppedProcess (obliqueBracket ℱ partiel2526Geom M) T n ω) -
      (stoppedValue M T ω ^ 2 - stoppedValue (obliqueBracket ℱ partiel2526Geom M) T ω)) 1
        partiel2526Geom = 1 := fun n => by
    have hf : (fun ω =>
        (stoppedProcess M T n ω ^ 2 - M 0 ω ^ 2 -
          stoppedProcess (obliqueBracket ℱ partiel2526Geom M) T n ω) -
        (stoppedValue M T ω ^ 2 - stoppedValue (obliqueBracket ℱ partiel2526Geom M) T ω)) =
        fun _ => (-1 : ℝ) := by
      funext ω
      rw [hBn, hB0]
      simp [stoppedProcess, stoppedValue, M]
    rw [hf, eLpNorm_const _ one_ne_zero (NeZero.ne partiel2526Geom)]
    simp
  simp only [hc]
  intro h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- Lines 544–553, corrected display (squared increments, survival indicator):
`⟨M^T⟩_n = ∑_{k=1}^n E((M_{T∧k}-M_{T∧(k-1)})² | ℱ_{k-1})
= ∑_{k=1}^n 1_{T≥k} Δ⟨M⟩_k = ⟨M⟩_{T∧n}`. -/
theorem source_partiel2526_wald_bracket_display_corrected
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (n : ℕ) :
    obliqueBracket ℱ μ (stoppedProcess M T) n =
      ∑ k ∈ Finset.range n,
        μ[fun ω => (stoppedProcess M T (k + 1) ω - stoppedProcess M T k ω) ^ 2 | ℱ k] ∧
    (∑ k ∈ Finset.range n,
        μ[fun ω => (stoppedProcess M T (k + 1) ω - stoppedProcess M T k ω) ^ 2 | ℱ k])
      =ᵐ[μ] ∑ k ∈ Finset.range n,
        {ω | (k : WithTop ℕ) < T ω}.indicator (obliqueBracketIncrement ℱ μ M k) ∧
    ∑ k ∈ Finset.range n,
        {ω | (k : WithTop ℕ) < T ω}.indicator (obliqueBracketIncrement ℱ μ M k) =
      stoppedProcess (obliqueBracket ℱ μ M) T n := by
  refine ⟨rfl, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr (wald_stopped_bracket_increment ℱ M hL2 hT)] with ω hω
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => hω k
  · funext ω
    rw [wald_stopped_sum_increment, Finset.sum_apply, partiel2526_obliqueBracket_zero,
      Pi.zero_apply, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Set.indicator]
    split_ifs
    · exact (sourceFootnote_obliqueBracket_increment ℱ M k ω).symm
    · rfl

end ProSto.Martingales
