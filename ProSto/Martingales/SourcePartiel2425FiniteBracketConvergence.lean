import ProSto.Martingales.SourcePartiel2425BracketSLLN
import ProSto.Martingales.WaldSourceTheorem
import ProSto.Martingales.DoobStoppingSourceProcess
import ProSto.Martingales.DoobBracketCompensatedSquareMartingale

/-!
# Partiel 2024–2025, exercise 4, part 1: finite bracket implies convergence

Source: `partiel-prosto-2024-2025.tex`, exercise "Raffinement de l'étude de la
convergence des martingales de carré intégrable" (lines 213–248), question 1
(lines 227–234), and its solution (lines 520–546).

Standing model: arbitrary probability space, arbitrary filtration `ℱ`, real
martingale `M` with `M n ∈ L²`, actual predictable bracket
`⟨M⟩ = obliqueBracket ℱ μ M` (`⟨M⟩_{n+1}` is `ℱ_n`-measurable), `⟨M⟩_∞ =
obliqueBracketInfinity` (`ℝ≥0∞`). `T_a = inf{n : ⟨M⟩_{n+1} > a}` is Mathlib's
`hittingAfter` of the process `n ↦ ⟨M⟩_{n+1}` in `(a, ∞)` from time `0`
(`⊤` if never). "`A ⊂ B` p.s." is stated literally as `μ (A ∩ Bᶜ) = 0`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- `T_a := inf{n ∈ ℕ : ⟨M⟩_{n+1} > a}`. -/
noncomputable def partiel2425T (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (M : ℕ → Ω → ℝ)
    (a : ℝ) : Ω → WithTop ℕ :=
  hittingAfter (fun n => obliqueBracket ℱ μ M (n + 1)) (Set.Ioi a) 0

/-- The definition of `T_a` (lines 227–228), unfolded: `T_a ≤ n` iff some
`⟨M⟩_{j+1} > a` with `j ≤ n`, and `T_a = ∞` iff `⟨M⟩_{n+1} ≤ a` for all `n`. -/
theorem source_partiel2425_T_def (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (a : ℝ) (ω : Ω) :
    (∀ n : ℕ, partiel2425T ℱ μ M a ω ≤ n ↔ ∃ j ≤ n, a < obliqueBracket ℱ μ M (j + 1) ω) ∧
    (partiel2425T ℱ μ M a ω = ⊤ ↔ ∀ n, obliqueBracket ℱ μ M (n + 1) ω ≤ a) := by
  constructor
  · intro n
    have h := hittingAfter_le_iff (u := fun n => obliqueBracket ℱ μ M (n + 1)) (s := Set.Ioi a)
      (n := 0) (ω := ω) (i := n)
    simpa [partiel2425T] using h
  · rw [partiel2425T, hittingAfter_eq_top_iff]
    simp

/-- The process `n ↦ ⟨M⟩_{n+1}` is adapted (predictability of the bracket). -/
theorem partiel2425_bracket_succ_adapted (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) :
    Adapted ℱ (fun n => obliqueBracket ℱ μ M (n + 1)) := fun n =>
  (partiel2425_bracket_succ_stronglyMeasurable ℱ M n).measurable

theorem partiel2425_T_isStoppingTime (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (a : ℝ) :
    IsStoppingTime ℱ (partiel2425T ℱ μ M a) :=
  (partiel2425_bracket_succ_adapted ℱ M).isStoppingTime_hittingAfter measurableSet_Ioi

/-- `⟨M⟩_{T_a} ≤ a` at every finite value of `T_a`. -/
theorem partiel2425_bracket_at_T_le (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) {a : ℝ}
    (ha : 0 < a) (ω : Ω) (n : ℕ) (hn : partiel2425T ℱ μ M a ω = n) :
    obliqueBracket ℱ μ M n ω ≤ a := by
  cases n with
  | zero => rw [partiel2425_bracket_zero]; exact ha.le
  | succ m =>
      have hlt : (m : WithTop ℕ) < partiel2425T ℱ μ M a ω := by
        rw [hn]; exact_mod_cast Nat.lt_succ_self m
      have := notMem_of_lt_hittingAfter hlt (Nat.zero_le m)
      simpa using this

theorem partiel2425_stopped_bracket_le (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) {a : ℝ}
    (ha : 0 < a) (n : ℕ) (ω : Ω) :
    stoppedProcess (obliqueBracket ℱ μ M) (partiel2425T ℱ μ M a) n ω ≤ a := by
  by_cases h : (n : WithTop ℕ) ≤ partiel2425T ℱ μ M a ω
  · rw [stoppedProcess_eq_of_le (u := obliqueBracket ℱ μ M) (i := n) h]
    cases n with
    | zero => rw [partiel2425_bracket_zero]; exact ha.le
    | succ m =>
        have hlt : (m : WithTop ℕ) < partiel2425T ℱ μ M a ω :=
          lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) h
        have := notMem_of_lt_hittingAfter hlt (Nat.zero_le m)
        simpa using this
  · push Not at h
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
    rw [stoppedProcess_eq_of_ge (u := obliqueBracket ℱ μ M) (i := n) h.le, ← ht]
    exact partiel2425_bracket_at_T_le ℱ M ha ω t ht.symm

/-- **Question 1(a)** with its solution (lines 230–231, 526–528): `⟨M⟩_{n+1}` is
`ℱ_n`-measurable and `≥ ⟨M⟩_n` (a.s.); for every `a > 0`, `T_a` is a stopping
time and `⟨M⟩_{T_a} ≤ a` (at finite values of `T_a`, on `{T_a = ∞}` for
`⟨M⟩_∞`, and along the stopped process). -/
theorem source_partiel2425_T_stopping_bracket_le (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) :
    (∀ n, StronglyMeasurable[ℱ n] (obliqueBracket ℱ μ M (n + 1))) ∧
    (∀ n, obliqueBracket ℱ μ M n ≤ᵐ[μ] obliqueBracket ℱ μ M (n + 1)) ∧
    ∀ a : ℝ, 0 < a →
      IsStoppingTime ℱ (partiel2425T ℱ μ M a) ∧
      (∀ ω (n : ℕ), partiel2425T ℱ μ M a ω = n → obliqueBracket ℱ μ M n ω ≤ a) ∧
      (∀ ω, partiel2425T ℱ μ M a ω = ⊤ →
        obliqueBracketInfinity (μ := μ) ℱ M ω ≤ ENNReal.ofReal a) ∧
      ∀ n ω, stoppedProcess (obliqueBracket ℱ μ M) (partiel2425T ℱ μ M a) n ω ≤ a := by
  refine ⟨partiel2425_bracket_succ_stronglyMeasurable ℱ M, obliqueBracket_le_succ_ae ℱ M,
    fun a ha => ⟨partiel2425_T_isStoppingTime ℱ M a, partiel2425_bracket_at_T_le ℱ M ha,
      fun ω hω => ?_, partiel2425_stopped_bracket_le ℱ M ha⟩⟩
  have hall := ((source_partiel2425_T_def (μ := μ) ℱ M a ω).2).1 hω
  refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
  cases n with
  | zero => rw [partiel2425_bracket_zero]; exact ha.le
  | succ m => exact hall m

/-- **Question 1(b)** with its solution (lines 232–233, 529–539): `X = M² - M_0² -
⟨M⟩` is a martingale, the stopped process `X^{T_a}` is a martingale issued from
`0`, `M^{T_a}` is a square-integrable martingale, and
`E(M²_{T_a∧n}) = E(M_0²) + E(⟨M⟩_{T_a∧n}) ≤ E(M_0²) + a`, so `M^{T_a}` is bounded
in `L²`. -/
theorem source_partiel2425_stopped_T_L2_bounded [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) (a : ℝ) (ha : 0 < a) :
    Martingale (obliqueBracketCompensatedSquare ℱ μ M) ℱ μ ∧
    Martingale (stoppedProcess (obliqueBracketCompensatedSquare ℱ μ M)
      (partiel2425T ℱ μ M a)) ℱ μ ∧
    stoppedProcess (obliqueBracketCompensatedSquare ℱ μ M) (partiel2425T ℱ μ M a) 0 = 0 ∧
    Martingale (stoppedProcess M (partiel2425T ℱ μ M a)) ℱ μ ∧
    (∀ n, MemLp (stoppedProcess M (partiel2425T ℱ μ M a) n) 2 μ) ∧
    (∀ n, ∫ ω, stoppedProcess M (partiel2425T ℱ μ M a) n ω ^ 2 ∂μ =
        ∫ ω, M 0 ω ^ 2 ∂μ +
          ∫ ω, stoppedProcess (obliqueBracket ℱ μ M) (partiel2425T ℱ μ M a) n ω ∂μ) ∧
    (∀ n, ∫ ω, stoppedProcess M (partiel2425T ℱ μ M a) n ω ^ 2 ∂μ ≤
        ∫ ω, M 0 ω ^ 2 ∂μ + a) ∧
    (⨆ n, ∫⁻ ω, ENNReal.ofReal (stoppedProcess M (partiel2425T ℱ μ M a) n ω ^ 2) ∂μ) < ∞ := by
  set T := partiel2425T ℱ μ M a with hTdef
  have hT : IsStoppingTime ℱ T := partiel2425_T_isStoppingTime ℱ M a
  have hX := martingale_obliqueBracketCompensatedSquare ℱ M hM hL2
  have hXT := (doobStopping_source_stopped_process μ ℱ _ T hT).1 hX
  have hX0 : stoppedProcess (obliqueBracketCompensatedSquare ℱ μ M) T 0 = 0 := by
    funext ω
    rw [stoppedProcess_eq_of_le (u := obliqueBracketCompensatedSquare ℱ μ M) (i := 0)
      (show ((0 : ℕ) : WithTop ℕ) ≤ T ω from bot_le)]
    simp [obliqueBracketCompensatedSquare, partiel2425_bracket_zero]
  have hMT := (doobStopping_source_stopped_process μ ℱ M T hT).1 hM
  have hL2T : ∀ n, MemLp (stoppedProcess M T n) 2 μ := memLp_stoppedProcess hT hL2
  have hmom := wald_stopped_second_moment ℱ M hM hL2 hT
  have hAint : ∀ n, Integrable (stoppedProcess (obliqueBracket ℱ μ M) T n) μ :=
    integrable_stoppedProcess hT (partiel2425_integrable_bracket ℱ M)
  have hle : ∀ n, ∫ ω, stoppedProcess M T n ω ^ 2 ∂μ ≤ ∫ ω, M 0 ω ^ 2 ∂μ + a := by
    intro n
    rw [hmom n]
    have : ∫ ω, stoppedProcess (obliqueBracket ℱ μ M) T n ω ∂μ ≤ ∫ _ω, a ∂μ :=
      integral_mono (hAint n) (integrable_const a)
        (fun ω => partiel2425_stopped_bracket_le ℱ M ha n ω)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
    linarith
  have hsup : (⨆ n, ∫⁻ ω, ENNReal.ofReal (stoppedProcess M T n ω ^ 2) ∂μ) < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top
      (r := ∫ ω, M 0 ω ^ 2 ∂μ + a))
    rw [← ofReal_integral_eq_lintegral_ofReal (hL2T n).integrable_sq
      (ae_of_all _ fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hle n)
  exact ⟨hX, hXT, hX0, hMT, hL2T, hmom, hle, hsup⟩

/-- `⋃_{a ≥ 1} {T_a = ∞} = {⟨M⟩_∞ < ∞}` (pointwise, `a` ranging over `1, 2, …`). -/
theorem partiel2425_union_T_top (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) :
    (⋃ k : ℕ, {ω | partiel2425T ℱ μ M ((k : ℝ) + 1) ω = ⊤}) =
      {ω | obliqueBracketInfinity (μ := μ) ℱ M ω < ⊤} := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk⟩
    have := (source_partiel2425_T_stopping_bracket_le (μ := μ) ℱ M).2.2 ((k : ℝ) + 1)
      (by positivity) |>.2.2.1 ω hk
    exact lt_of_le_of_lt this ENNReal.ofReal_lt_top
  · intro h
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt h.ne
    refine ⟨k, ((source_partiel2425_T_def (μ := μ) ℱ M _ ω).2).2 fun n => ?_⟩
    have h1 : ENNReal.ofReal (obliqueBracket ℱ μ M (n + 1) ω) ≤ (k : ℝ≥0∞) :=
      (le_iSup (fun n => ENNReal.ofReal (obliqueBracket ℱ μ M n ω)) (n + 1)).trans hk.le
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    linarith

/-- **Question 1(c)** with its solution (lines 234, 540–546): for every `a > 0`,
`M^{T_a}` converges a.s. and in `L²`; `⋃_{a≥1}{T_a=∞} = {⟨M⟩_∞ < ∞}`; and
`{⟨M⟩_∞ < ∞} ⊂ {M_n →}` almost surely, i.e. `μ({⟨M⟩_∞<∞} ∩ {M_n →}ᶜ) = 0`. -/
theorem source_partiel2425_finite_bracket_converges [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) :
    (∀ a : ℝ, 0 < a → ∃ L : Ω → ℝ, MemLp L 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => stoppedProcess M (partiel2425T ℱ μ M a) n ω) atTop
        (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (stoppedProcess M (partiel2425T ℱ μ M a) n - L) 2 μ) atTop
        (𝓝 0)) ∧
    (∀ a : ℝ, ∀ ω, partiel2425T ℱ μ M a ω = ⊤ →
      ∀ n, stoppedProcess M (partiel2425T ℱ μ M a) n ω = M n ω) ∧
    (⋃ k : ℕ, {ω | partiel2425T ℱ μ M ((k : ℝ) + 1) ω = ⊤}) =
      {ω | obliqueBracketInfinity (μ := μ) ℱ M ω < ⊤} ∧
    μ ({ω | obliqueBracketInfinity (μ := μ) ℱ M ω < ⊤} ∩
      {ω | ∃ l, Tendsto (fun n => M n ω) atTop (𝓝 l)}ᶜ) = 0 := by
  have hconv : ∀ a : ℝ, 0 < a → ∃ L : Ω → ℝ, MemLp L 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => stoppedProcess M (partiel2425T ℱ μ M a) n ω) atTop
        (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (stoppedProcess M (partiel2425T ℱ μ M a) n - L) 2 μ) atTop
        (𝓝 0) := by
    intro a ha
    obtain ⟨-, -, -, hMT, -, -, -, hsup⟩ := source_partiel2425_stopped_T_L2_bounded ℱ M hM hL2 a ha
    obtain ⟨L, hL, hae, hL2c, -⟩ := l2Bounded_martingale_full_source_theorem ℱ _ hMT hsup
    exact ⟨L, hL, hae, hL2c⟩
  have heq : ∀ a : ℝ, ∀ ω, partiel2425T ℱ μ M a ω = ⊤ →
      ∀ n, stoppedProcess M (partiel2425T ℱ μ M a) n ω = M n ω := fun a ω h n => by
    rw [stoppedProcess_eq_of_le (u := M) (i := n) (by rw [h]; exact le_top)]
  refine ⟨hconv, heq, partiel2425_union_T_top ℱ M, ?_⟩
  have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ l, Tendsto (fun n =>
      stoppedProcess M (partiel2425T ℱ μ M ((k : ℝ) + 1)) n ω) atTop (𝓝 l) := by
    refine ae_all_iff.2 fun k => ?_
    obtain ⟨L, -, hae, -⟩ := hconv ((k : ℝ) + 1) (by positivity)
    filter_upwards [hae] with ω hω
    exact ⟨L ω, hω⟩
  rw [← ae_iff.mp (show ∀ᵐ ω ∂μ, ω ∉ ({ω | obliqueBracketInfinity (μ := μ) ℱ M ω < ⊤} ∩
      {ω | ∃ l, Tendsto (fun n => M n ω) atTop (𝓝 l)}ᶜ) from ?_)]
  · congr 1; ext ω; simp
  filter_upwards [hall] with ω hω
  rintro ⟨hfin, hnot⟩
  rw [← partiel2425_union_T_top ℱ M] at hfin
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hfin
  obtain ⟨l, hl⟩ := hω k
  exact hnot ⟨l, hl.congr fun n => heq _ ω hk n⟩

/-- Standing setup of exercise 4 (lines 215–221): the increasing process of a
square-integrable martingale is the predictable bracket: `⟨M⟩_0 = 0`, `⟨M⟩_{n+1}`
is `ℱ_n`-measurable, `⟨M⟩` is a.s. nonnegative and nondecreasing, and
`M² - ⟨M⟩ - M_0²` is a martingale (Doob decomposition of the submartingale `M²`). -/
theorem source_partiel2425_increasing_process [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) :
    obliqueBracket ℱ μ M 0 = 0 ∧
    (∀ n, StronglyMeasurable[ℱ n] (obliqueBracket ℱ μ M (n + 1))) ∧
    (∀ᵐ ω ∂μ, Monotone (fun n => obliqueBracket ℱ μ M n ω) ∧
      ∀ n, 0 ≤ obliqueBracket ℱ μ M n ω) ∧
    Martingale (fun n ω => M n ω ^ 2 - obliqueBracket ℱ μ M n ω - M 0 ω ^ 2) ℱ μ :=
  ⟨by funext ω; exact partiel2425_bracket_zero ℱ M ω,
    partiel2425_bracket_succ_stronglyMeasurable ℱ M,
    obliqueBracket_increasing_and_nonneg_ae ℱ M,
    martingale_obliqueBracketCompensatedSquare ℱ M hM hL2⟩

end ProSto.Martingales
