import ProSto.Martingales.SourceCriticalGaltonWatson
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.HittingTime

/-!
# Partiel 2026–2027, exercice « Galton–Watson critique »

Source: `partiel-prosto-2026-2027.tex`, statement lines 119–135, solution
("Éléments de solution") lines 445–470.

* Model (l. 121–123): a Galton–Watson process `(Z_n)` started at `Z_0 = 1` with
  reproduction law `(δ₀ + δ₂)/2` (zero or two children with probability `1/2` each,
  independently). We use the project's accepted model structure
  `ProSto.Markov.IsGaltonWatsonModel P partielGWLaw V` and `Z_n = gwGeneration V n`
  (as a real process: `ProSto.Martingales.gwRealPopulation V`).
* « Fait admis » (l. 123–124): `(Z_n)` is a martingale for its natural filtration.
  It is *proved* here (`partiel2627_gw_martingale`), and the abstract optional-stopping
  argument of question 1 takes the martingale property as a hypothesis.
* `T_a = inf {n ≥ 0 : Z_n ≥ a}` (l. 125) is Mathlib's `hittingAfter Z (Ici a) 0`,
  with values in `WithTop ℕ = ℕ ∪ {∞}`.
* Question 1 (l. 127–128) and its solution (l. 448–452).
* Question 2 (l. 129–132) and its solution (l. 453–467), following the solution's
  argument: martingale convergence, integer sequences are stationary, the branching
  bound `P(Z_N = ⋯ = Z_{N+r} = k) ≤ (1 - 2^{-k})^r`, countable union, absorption at `0`.
-/

open MeasureTheory ProbabilityTheory Filter Set ProSto.Markov ProSto.Conditioning
  ProSto.Martingales
open scoped ENNReal Topology NNReal

noncomputable section
namespace ProSto.Exams

local notation "Row" => ℕ → ℕ

/-! ### Abstract part of question 1: optional stopping at `T_a ∧ n` -/

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Line 125, abstractly: `T_a = inf {n ≥ 0 : Z_n ≥ a}` for a real process `Z`
(`⊤` if the set is empty). -/
def partielHitTime (Z : ℕ → Ω → ℝ) (a : ℝ) : Ω → WithTop ℕ :=
  hittingAfter Z (Ici a) 0

theorem partielHitTime_le_iff (Z : ℕ → Ω → ℝ) (a : ℝ) (ω : Ω) (n : ℕ) :
    partielHitTime Z a ω ≤ n ↔ ∃ j ≤ n, a ≤ Z j ω := by
  have := hittingAfter_le_iff (u := Z) (s := Ici a) (n := 0) (ω := ω) (i := n)
  simpa [partielHitTime] using this

theorem partielHitTime_lt_top_iff (Z : ℕ → Ω → ℝ) (a : ℝ) (ω : Ω) :
    partielHitTime Z a ω < ⊤ ↔ ∃ n, a ≤ Z n ω := by
  rw [lt_top_iff_ne_top, Ne, partielHitTime, hittingAfter_eq_top_iff]
  simp

/-- The defining property of `T_a` as an infimum: `T_a ≤ n` iff some `j ≤ n` has
`Z_j ≥ a`, `T_a = ⊤` iff no `n` has `Z_n ≥ a`, and when finite `Z_{T_a} ≥ a`
and `T_a` is the least such index. -/
theorem partielHitTime_spec (Z : ℕ → Ω → ℝ) (a : ℝ) (ω : Ω) :
    (∀ n : ℕ, partielHitTime Z a ω ≤ n ↔ ∃ j ≤ n, a ≤ Z j ω) ∧
      (partielHitTime Z a ω = ⊤ ↔ ∀ n, Z n ω < a) ∧
      (∀ n : ℕ, partielHitTime Z a ω = n ↔ a ≤ Z n ω ∧ ∀ j < n, Z j ω < a) := by
  refine ⟨partielHitTime_le_iff Z a ω, ?_, fun n => ?_⟩
  · constructor
    · intro h n
      by_contra hc
      have := (partielHitTime_lt_top_iff Z a ω).2 ⟨n, not_lt.1 hc⟩
      rw [h] at this; exact lt_irrefl _ this
    · intro h
      by_contra hne
      obtain ⟨n, hn⟩ := (partielHitTime_lt_top_iff Z a ω).1 (lt_top_iff_ne_top.2 hne)
      exact absurd hn (not_le.2 (h n))
  · constructor
    · intro h
      have h1 := (partielHitTime_le_iff Z a ω n).1 h.le
      obtain ⟨j, hj, hjZ⟩ := h1
      refine ⟨?_, fun i hi => ?_⟩
      · rcases hj.lt_or_eq with hj | rfl
        · have : partielHitTime Z a ω ≤ j := (partielHitTime_le_iff Z a ω j).2 ⟨j, le_rfl, hjZ⟩
          rw [h] at this; norm_cast at this; omega
        · exact hjZ
      · by_contra hc
        have : partielHitTime Z a ω ≤ i :=
          (partielHitTime_le_iff Z a ω i).2 ⟨i, le_rfl, not_lt.1 hc⟩
        rw [h] at this; norm_cast at this; omega
    · rintro ⟨hn, hlt⟩
      apply le_antisymm ((partielHitTime_le_iff Z a ω n).2 ⟨n, le_rfl, hn⟩)
      by_contra hc
      push Not at hc
      have hne : partielHitTime Z a ω ≠ ⊤ := ne_top_of_lt hc
      lift partielHitTime Z a ω to ℕ using hne with t ht
      have hc' : t < n := WithTop.coe_lt_coe.mp hc
      obtain ⟨j, hj, hjZ⟩ := (partielHitTime_le_iff Z a ω t).1 ht.symm.le
      exact absurd hjZ (not_le.2 (hlt j (by omega)))

/-- `T_a` is a stopping time for any filtration to which `Z` is adapted. -/
theorem partielHitTime_isStoppingTime {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {Z : ℕ → Ω → ℝ} (hZ : StronglyAdapted ℱ Z) (a : ℝ) :
    IsStoppingTime ℱ (partielHitTime Z a) :=
  hZ.adapted.isStoppingTime_hittingAfter measurableSet_Ici

/-- Solution line 448–449, abstract form: for a martingale `Z` (the « fait admis » of
lines 123–124 enters only through the hypothesis `hmart`), `T_a ∧ n` is a stopping
time bounded by `n` and, by Doob's optional stopping theorem,
`E(Z_{T_a ∧ n}) = E(Z_0)`. -/
theorem partiel_optional_stopping_min {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {Z : ℕ → Ω → ℝ} (hmart : Martingale Z ℱ P) (a : ℝ) (n : ℕ) :
    IsStoppingTime ℱ (fun ω => min (partielHitTime Z a ω) n) ∧
      (∀ ω, min (partielHitTime Z a ω) n ≤ n) ∧
      ∫ ω, stoppedValue Z (fun ω => min (partielHitTime Z a ω) n) ω ∂P = ∫ ω, Z 0 ω ∂P := by
  have hτ : IsStoppingTime ℱ (partielHitTime Z a) :=
    partielHitTime_isStoppingTime hmart.stronglyAdapted a
  have hτn := hτ.min_const n
  have hbdd : ∀ ω, min (partielHitTime Z a ω) n ≤ n := fun ω => min_le_right _ _
  refine ⟨hτn, hbdd, le_antisymm ?_ ?_⟩
  · have h := hmart.submartingale.expected_stoppedValue_mono hτn (isStoppingTime_const ℱ n)
      (fun ω => hbdd ω) (N := n) (fun ω => le_rfl)
    have h2 := hmart.setIntegral_eq (Nat.zero_le n) (s := univ) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h2
    calc _ ≤ ∫ ω, stoppedValue Z (fun _ => (n : WithTop ℕ)) ω ∂P := h
      _ = ∫ ω, Z n ω ∂P := rfl
      _ = ∫ ω, Z 0 ω ∂P := h2.symm
  · have h := hmart.submartingale.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτn
      (fun ω => by simp) (N := n) hbdd
    exact h

/-- Solution lines 450–452, abstract form, for a nonnegative martingale `Z` and `a > 0`:
`Z_{T_a∧n} ≥ a 1_{T_a ≤ n}`, hence `P(T_a ≤ n) ≤ E(Z_0)/a`; letting `n → ∞`,
`P(T_a < ∞) ≤ E(Z_0)/a`; and `{T_a < ∞} = {∃ n, Z_n ≥ a}`. -/
theorem partiel_hitTime_tail {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {Z : ℕ → Ω → ℝ} (hmart : Martingale Z ℱ P) (hnn : ∀ n ω, 0 ≤ Z n ω)
    {a : ℝ} (ha : 0 < a) :
    (∀ (n : ℕ) ω, a * {ω | partielHitTime Z a ω ≤ n}.indicator (1 : Ω → ℝ) ω ≤
        stoppedValue Z (fun ω => min (partielHitTime Z a ω) n) ω) ∧
      (∀ n : ℕ, P.real {ω | partielHitTime Z a ω ≤ n} ≤ (∫ ω, Z 0 ω ∂P) / a) ∧
      P.real {ω | partielHitTime Z a ω < ⊤} ≤ (∫ ω, Z 0 ω ∂P) / a ∧
      {ω | partielHitTime Z a ω < ⊤} = {ω | ∃ n, a ≤ Z n ω} := by
  have hτ : IsStoppingTime ℱ (partielHitTime Z a) :=
    partielHitTime_isStoppingTime hmart.stronglyAdapted a
  have hptw : ∀ (n : ℕ) ω, a * {ω | partielHitTime Z a ω ≤ n}.indicator (1 : Ω → ℝ) ω ≤
      stoppedValue Z (fun ω => min (partielHitTime Z a ω) n) ω := by
    intro n ω
    by_cases h : partielHitTime Z a ω ≤ n
    · rw [indicator_of_mem (show ω ∈ {ω | partielHitTime Z a ω ≤ n} from h), Pi.one_apply,
        mul_one]
      have hne : partielHitTime Z a ω ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) h
      have hmem : Z (partielHitTime Z a ω).untopA ω ∈ Ici a :=
        hittingAfter_mem_set_of_ne_top hne
      simp only [stoppedValue, min_eq_left h]
      exact hmem
    · rw [indicator_of_notMem (show ω ∉ {ω | partielHitTime Z a ω ≤ n} from h), mul_zero]
      exact hnn _ ω
  have hmeas : ∀ n : ℕ, MeasurableSet {ω | partielHitTime Z a ω ≤ n} :=
    fun n => ℱ.le n _ (hτ n)
  have hbound : ∀ n : ℕ, P.real {ω | partielHitTime Z a ω ≤ n} ≤ (∫ ω, Z 0 ω ∂P) / a := by
    intro n
    obtain ⟨hτn, hbdd, hE⟩ := partiel_optional_stopping_min hmart a n
    have hint : Integrable (stoppedValue Z (fun ω => min (partielHitTime Z a ω) n)) P :=
      hmart.submartingale.integrable_stoppedValue hτn hbdd
    have h1 : ∫ ω, a * {ω | partielHitTime Z a ω ≤ n}.indicator (1 : Ω → ℝ) ω ∂P ≤
        ∫ ω, stoppedValue Z (fun ω => min (partielHitTime Z a ω) n) ω ∂P :=
      integral_mono ((integrable_indicator_iff (hmeas n)).2 (integrable_const _).integrableOn
        |>.const_mul a) hint (hptw n)
    rw [integral_const_mul, integral_indicator_one (hmeas n), hE] at h1
    rw [le_div_iff₀ ha]; linarith
  have hU : {ω | partielHitTime Z a ω < ⊤} = ⋃ n : ℕ, {ω | partielHitTime Z a ω ≤ n} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      lift partielHitTime Z a ω to ℕ using h.ne with t
      exact ⟨t, le_rfl⟩
    · rintro ⟨n, hn⟩
      exact lt_of_le_of_lt hn (WithTop.coe_lt_top n)
  have hmono : Monotone fun n : ℕ => {ω | partielHitTime Z a ω ≤ n} :=
    fun i j hij ω hω => by
      simp only [mem_ofPred_eq] at hω ⊢
      exact hω.trans (WithTop.coe_le_coe.2 hij)
  refine ⟨hptw, hbound, ?_, ?_⟩
  · rw [hU]
    have := tendsto_measure_iUnion_atTop (μ := P) hmono
    have h2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
    exact le_of_tendsto' h2 fun n => hbound n
  · ext ω; exact partielHitTime_lt_top_iff Z a ω

/-- For a natural-valued sequence and a real `a > 0`:
`sup_n u_n ≥ a` (supremum in `[0, ∞]`) iff some `u_n ≥ a`. -/
theorem partiel_nat_iSup_ge_iff (u : ℕ → ℕ) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a ≤ ⨆ n, (u n : ℝ≥0∞) ↔ ∃ n, a ≤ (u n : ℝ) := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    set M : ℕ := ⌈a⌉₊ - 1
    have hceil : 1 ≤ ⌈a⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ha).ne'
    have hM : ((M : ℕ) : ℝ) < a := Nat.lt_ceil.1 (by omega)
    have hle : ∀ n, u n ≤ M := fun n => by
      have := Nat.lt_ceil.2 (hc n); omega
    have hsup : (⨆ n, (u n : ℝ≥0∞)) ≤ (M : ℝ≥0∞) :=
      iSup_le fun n => by exact_mod_cast hle n
    have h' : ENNReal.ofReal a ≤ ENNReal.ofReal (M : ℝ) := by
      rw [ENNReal.ofReal_natCast]; exact h.trans hsup
    rw [ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at h'
    linarith
  · rintro ⟨n, hn⟩
    refine le_trans ?_ (le_iSup _ n)
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hn

end Abstract

/-! ### The model of lines 121–123 -/

/-- Reproduction law of line 122: zero or two children with probability `1/2` each,
`μ = (δ₀ + δ₂)/2`. -/
def partielGWLaw : Measure ℕ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2

instance partielGWLaw_isProbability : IsProbabilityMeasure partielGWLaw := by
  constructor
  simp only [partielGWLaw, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  exact ENNReal.inv_two_add_inv_two

theorem partielGWLaw_integrable : Integrable (fun y : ℕ => (y : ℝ)) partielGWLaw := by
  refine Integrable.add_measure ?_ ?_ <;>
    exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem partielGWLaw_zero : partielGWLaw.real {0} = 1 / 2 := by
  simp [partielGWLaw, measureReal_def, Measure.add_apply]

theorem partielGWLaw_two : partielGWLaw.real {2} = 1 / 2 := by
  simp [partielGWLaw, measureReal_def, Measure.add_apply]

theorem partielGWLaw_support : partielGWLaw ({0, 2} : Set ℕ)ᶜ = 0 := by
  simp [partielGWLaw, Measure.add_apply]

theorem partielGWLaw_mean : galtonWatsonOffspringMean partielGWLaw = 1 := by
  rw [galtonWatsonOffspringMean, partielGWLaw, integral_add_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  · norm_num
  · exact (integrable_dirac (by simp)).smul_measure (by simp)
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

/-- Lines 121–123 (definitional claim): the reproduction law `partielGWLaw` gives mass
`1/2` to `0` and to `2` and none elsewhere (zero or two children with probability
`1/2` each); in a model `IsGaltonWatsonModel P partielGWLaw V` the offspring numbers
`X_{n+1,k}` are independent of law `partielGWLaw`, `Z_0 = 1` a.s. and
`Z_{n+1} = ∑_{k < Z_n} X_{n+1,k}`; such a model exists. -/
theorem partiel2627_gw_model :
    partielGWLaw.real {0} = 1 / 2 ∧ partielGWLaw.real {2} = 1 / 2 ∧
      partielGWLaw ({0, 2} : Set ℕ)ᶜ = 0 ∧
      (∀ {Ω : Type _} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (V : ℕ → Ω → Row), IsGaltonWatsonModel P partielGWLaw V →
        (∀ n ω, gwGeneration V (n + 1) ω =
            ∑ k ∈ Finset.range (gwGeneration V n ω), V (n + 1) ω k) ∧
          (∀ᵐ ω ∂P, gwGeneration V 0 ω = 1) ∧
          (∀ p : ℕ × ℕ, HasLaw (fun ω => V (p.1 + 1) ω p.2) partielGWLaw P) ∧
          iIndepFun (fun (p : ℕ × ℕ) ω => V (p.1 + 1) ω p.2) P) ∧
      ∃ P : Measure (ℕ → Row), IsProbabilityMeasure P ∧
        IsGaltonWatsonModel P partielGWLaw (fun j v => v j) :=
  ⟨partielGWLaw_zero, partielGWLaw_two, partielGWLaw_support,
    fun P _ _ hM => source_critical_gw_recursion (P := P) hM,
    isGaltonWatsonModel_exists partielGWLaw⟩

section Model

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : ℕ → Ω → Row}

/-- Lines 123–124 (the « fait admis », here proved): `(Z_n)` is a martingale for its
natural filtration `σ(Z_0, …, Z_n)`; it is nonnegative and `E(Z_n) = 1`. -/
theorem partiel2627_gw_martingale (hM : IsGaltonWatsonModel P partielGWLaw V) :
    Martingale (gwRealPopulation V) (gwNaturalFiltration hM.measurable) P ∧
      (∀ n ω, 0 ≤ gwRealPopulation V n ω) ∧
      ∀ n, ∫ ω, gwRealPopulation V n ω ∂P = 1 := by
  obtain ⟨h1, h2, h3, -⟩ := source_critical_galton_watson_not_UI hM partielGWLaw_integrable
    (by rw [partielGWLaw_zero]; norm_num) partielGWLaw_mean
  exact ⟨h1, h2, fun n => (h3 n).2⟩

/-- Line 125: `T_a = inf {n ≥ 0 : Z_n ≥ a}` for the Galton–Watson population. -/
def partielGWHitTime (V : ℕ → Ω → Row) (a : ℝ) : Ω → WithTop ℕ :=
  partielHitTime (gwRealPopulation V) a

/-- Line 125: `T_a` is the infimum of `{n ≥ 0 : Z_n ≥ a}` (`∞` if empty) and a
stopping time for the natural filtration. -/
theorem partiel2627_gw_hitTime (hM : IsGaltonWatsonModel P partielGWLaw V) (a : ℝ) :
    (∀ ω, (∀ n : ℕ, partielGWHitTime V a ω ≤ n ↔ ∃ j ≤ n, a ≤ (gwGeneration V j ω : ℝ)) ∧
      (partielGWHitTime V a ω = ⊤ ↔ ∀ n, (gwGeneration V n ω : ℝ) < a) ∧
      (∀ n : ℕ, partielGWHitTime V a ω = n ↔
        a ≤ (gwGeneration V n ω : ℝ) ∧ ∀ j < n, (gwGeneration V j ω : ℝ) < a)) ∧
      IsStoppingTime (gwNaturalFiltration hM.measurable) (partielGWHitTime V a) :=
  ⟨fun ω => partielHitTime_spec (gwRealPopulation V) a ω,
    partielHitTime_isStoppingTime (partiel2627_gw_martingale hM).1.stronglyAdapted a⟩

/-- Solution lines 448–449: `T_a ∧ n` is a bounded stopping time and
`E(Z_{T_a ∧ n}) = E(Z_0) = 1`. -/
theorem partiel2627_gw_optional_stopping (hM : IsGaltonWatsonModel P partielGWLaw V)
    (a : ℝ) (n : ℕ) :
    IsStoppingTime (gwNaturalFiltration hM.measurable)
        (fun ω => min (partielGWHitTime V a ω) n) ∧
      (∀ ω, min (partielGWHitTime V a ω) n ≤ n) ∧
      ∫ ω, stoppedValue (gwRealPopulation V) (fun ω => min (partielGWHitTime V a ω) n) ω ∂P =
        ∫ ω, gwRealPopulation V 0 ω ∂P ∧
      ∫ ω, gwRealPopulation V 0 ω ∂P = 1 := by
  obtain ⟨hmart, -, hE⟩ := partiel2627_gw_martingale hM
  obtain ⟨h1, h2, h3⟩ := partiel_optional_stopping_min hmart a n
  exact ⟨h1, h2, h3, hE 0⟩

/-- Solution lines 450–452 (for every `a > 0`, in particular `a ≥ 2`):
`Z_{T_a∧n} ≥ a 1_{T_a ≤ n}`, `P(T_a ≤ n) ≤ 1/a`, `P(T_a < ∞) ≤ 1/a`, and
`{sup_n Z_n ≥ a} = {T_a < ∞}` (supremum in `[0, ∞]`). -/
theorem partiel2627_gw_hitTime_tail (hM : IsGaltonWatsonModel P partielGWLaw V)
    {a : ℝ} (ha : 0 < a) :
    (∀ (n : ℕ) ω, a * {ω | partielGWHitTime V a ω ≤ n}.indicator (1 : Ω → ℝ) ω ≤
        stoppedValue (gwRealPopulation V) (fun ω => min (partielGWHitTime V a ω) n) ω) ∧
      (∀ n : ℕ, P.real {ω | partielGWHitTime V a ω ≤ n} ≤ 1 / a) ∧
      P.real {ω | partielGWHitTime V a ω < ⊤} ≤ 1 / a ∧
      {ω | ENNReal.ofReal a ≤ ⨆ n, (gwGeneration V n ω : ℝ≥0∞)} =
        {ω | partielGWHitTime V a ω < ⊤} := by
  obtain ⟨hmart, hnn, hE⟩ := partiel2627_gw_martingale hM
  obtain ⟨h1, h2, h3, h4⟩ := partiel_hitTime_tail hmart hnn ha
  rw [hE 0] at h2 h3
  refine ⟨h1, h2, h3, ?_⟩
  rw [partielGWHitTime, h4]
  ext ω
  exact partiel_nat_iSup_ge_iff (fun n => gwGeneration V n ω) ha

/-- Question 1 (lines 127–128): for `a ≥ 2`, `P(sup_{n ≥ 0} Z_n ≥ a) ≤ 1/a`
(supremum in `[0, ∞]`). -/
theorem partiel2627_gw_q1 (hM : IsGaltonWatsonModel P partielGWLaw V) {a : ℝ} (ha : 2 ≤ a) :
    P.real {ω | ENNReal.ofReal a ≤ ⨆ n, (gwGeneration V n ω : ℝ≥0∞)} ≤ 1 / a := by
  obtain ⟨-, -, h3, h4⟩ := partiel2627_gw_hitTime_tail hM (by linarith : (0 : ℝ) < a)
  rw [h4]; exact h3

/-! ### Question 2 -/

/-- Hint (a), line 131: a convergent sequence of integers is stationary. -/
theorem partiel_nat_seq_stationary {u : ℕ → ℕ} {c : ℝ}
    (h : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 c)) : ∃ N k, ∀ n ≥ N, u n = k := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h (1 / 2) (by norm_num)
  refine ⟨N, u N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 := hN N le_rfl
  rw [Real.dist_eq] at h1 h2
  have h3 : |(u n : ℝ) - u N| < 1 := by
    calc |(u n : ℝ) - u N| = |((u n : ℝ) - c) - ((u N : ℝ) - c)| := by ring_nf
      _ ≤ |(u n : ℝ) - c| + |(u N : ℝ) - c| := abs_sub _ _
      _ < 1 := by linarith
  have h4 : |((u n : ℤ) - u N : ℤ)| < 1 := by exact_mod_cast h3
  have : (u n : ℤ) - u N = 0 := Int.abs_lt_one_iff.1 h4
  omega

/-- History σ-algebra of the rows `V 0, …, V m`. -/
def partielRowHistory (V : ℕ → Ω → Row) (m : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ (Iic m : Set ℕ), MeasurableSpace.comap (V i) inferInstance

theorem partiel_gwGeneration_measurable_history (V : ℕ → Ω → Row) {m j : ℕ} (hj : j ≤ m) :
    Measurable[partielRowHistory V m] (gwGeneration V j) := by
  have hV : ∀ i ≤ m, Measurable[partielRowHistory V m] (V i) := fun i hi =>
    Measurable.of_comap_le (le_iSup₂ (f := fun i (_ : i ∈ (Iic m : Set ℕ)) =>
      MeasurableSpace.comap (V i) inferInstance) i hi)
  induction j with
  | zero =>
    change Measurable[partielRowHistory V m] fun ω => V 0 ω 0
    exact (measurable_pi_apply 0).comp (hV 0 (Nat.zero_le _))
  | succ k ih =>
    change Measurable[partielRowHistory V m]
      fun ω => galtonWatsonNextPopulation (gwGeneration V k ω) (V (k + 1) ω)
    exact galtonWatsonNextPopulation_measurable.comp ((ih (by omega)).prodMk (hV _ hj))

theorem partiel_rowHistory_le (hM : IsGaltonWatsonModel P partielGWLaw V) (m : ℕ) :
    partielRowHistory V m ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun i _ => (hM.measurable i).comap_le

/-- Independence of the next row from the history: for `A ∈ σ(V_0, …, V_m)` and a
measurable set `C` of rows, `P(A ∩ {V_{m+1} ∈ C}) = P(A) P(V_{m+1} ∈ C)`. -/
theorem partiel_history_indep (hM : IsGaltonWatsonModel P partielGWLaw V) {m : ℕ}
    {A : Set Ω} (hA : MeasurableSet[partielRowHistory V m] A) {C : Set Row}
    (hC : MeasurableSet C) :
    P (A ∩ V (m + 1) ⁻¹' C) = P A * P (V (m + 1) ⁻¹' C) := by
  have hind := (iIndepFun_iff_iIndep (fun _ => inferInstance) V P).1 hM.indep
  have hI := indep_iSup_of_disjoint (fun i => (hM.measurable i).comap_le) hind
    (S := (Iic m : Set ℕ)) (T := ({m + 1} : Set ℕ))
    (Set.disjoint_singleton_right.2 (by simp))
  refine (Indep_iff _ _ P).1 hI A _ hA ?_
  refine le_iSup₂ (f := fun i (_ : i ∈ ({m + 1} : Set ℕ)) =>
    MeasurableSpace.comap (V i) inferInstance) (m + 1) rfl _ ⟨C, hC, rfl⟩

/-- `P(X_{m+1,1} = ⋯ = X_{m+1,k} = 0) = μ(0)^k = 2^{-k}`: the probability that `k`
individuals of generation `m` have no children at all. -/
theorem partiel_row_extinct_prob (hM : IsGaltonWatsonModel P partielGWLaw V) (m k : ℕ) :
    P.real (V (m + 1) ⁻¹' {r | galtonWatsonNextPopulation k r = 0}) = (2⁻¹ : ℝ) ^ k := by
  have hmeasf : Measurable fun r : Row => galtonWatsonNextPopulation k r :=
    galtonWatsonNextPopulation_measurable.comp (measurable_const.prodMk measurable_id)
  have hlaw := hM.offspring_law m
  have h1 : P (V (m + 1) ⁻¹' {r | galtonWatsonNextPopulation k r = 0}) =
      galtonWatsonTransitionMeasure partielGWLaw k {0} := by
    rw [galtonWatsonTransitionMeasure, Measure.map_apply hmeasf (measurableSet_singleton 0),
      ← hlaw.map_eq, Measure.map_apply (hM.measurable _) (hmeasf (measurableSet_singleton 0))]
    rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [galtonWatsonNextPopulation]
  obtain ⟨S, -, -, hSK⟩ := hM.markov
  obtain ⟨⟨S', -, -, hSK', -, hz⟩, -⟩ := source_critical_gw_markov_footnote hM
    (by rw [partielGWLaw_zero]; norm_num)
  have := (hz k hk.ne').2.1
  rw [hSK'] at this
  rw [measureReal_def, h1, this, partielGWLaw_zero]
  norm_num

/-- Solution lines 462–463 and hint (b) of line 132: when the population equals `k`,
it becomes extinct at the next generation with probability `2^{-k}`:
`P(Z_n = k, Z_{n+1} = 0) = 2^{-k} P(Z_n = k)`, i.e. `P(Z_{n+1} = 0 | Z_n = k) = 2^{-k}`
whenever `P(Z_n = k) > 0`. -/
theorem partiel2627_gw_extinction_next (hM : IsGaltonWatsonModel P partielGWLaw V)
    (n k : ℕ) :
    P.real {ω | gwGeneration V n ω = k ∧ gwGeneration V (n + 1) ω = 0} =
        (2⁻¹ : ℝ) ^ k * P.real {ω | gwGeneration V n ω = k} ∧
      (P {ω | gwGeneration V n ω = k} ≠ 0 →
        (cond P {ω | gwGeneration V n ω = k}).real {ω | gwGeneration V (n + 1) ω = 0} =
          (2⁻¹ : ℝ) ^ k) := by
  have hA : MeasurableSet[partielRowHistory V n] {ω | gwGeneration V n ω = k} :=
    partiel_gwGeneration_measurable_history V le_rfl (measurableSet_singleton k)
  have hC : MeasurableSet {r : Row | galtonWatsonNextPopulation k r = 0} :=
    (galtonWatsonNextPopulation_measurable.comp (measurable_const.prodMk measurable_id))
      (measurableSet_singleton 0)
  have hset : {ω | gwGeneration V n ω = k ∧ gwGeneration V (n + 1) ω = 0} =
      {ω | gwGeneration V n ω = k} ∩
        V (n + 1) ⁻¹' {r | galtonWatsonNextPopulation k r = 0} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [← h1]; exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      change galtonWatsonNextPopulation (gwGeneration V n ω) (V (n + 1) ω) = 0
      rw [h1]; exact h2
  have hjoint : P.real {ω | gwGeneration V n ω = k ∧ gwGeneration V (n + 1) ω = 0} =
      (2⁻¹ : ℝ) ^ k * P.real {ω | gwGeneration V n ω = k} := by
    rw [hset, measureReal_def, partiel_history_indep hM hA hC, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, partiel_row_extinct_prob hM n k, mul_comm]
  refine ⟨hjoint, fun hpos => ?_⟩
  have hmA : MeasurableSet {ω | gwGeneration V n ω = k} :=
    (gwGeneration_measurable hM.measurable n) (measurableSet_singleton k)
  rw [measureReal_def, cond_apply hmA, ENNReal.toReal_mul]
  have hinter : {ω | gwGeneration V n ω = k} ∩ {ω | gwGeneration V (n + 1) ω = 0} =
      {ω | gwGeneration V n ω = k ∧ gwGeneration V (n + 1) ω = 0} := rfl
  rw [hinter, ← measureReal_def, hjoint, ENNReal.toReal_inv, ← measureReal_def]
  have : P.real {ω | gwGeneration V n ω = k} ≠ 0 := by
    rw [measureReal_def]; exact ENNReal.toReal_ne_zero.2 ⟨hpos, measure_ne_top _ _⟩
  field_simp

/-- The natural filtration `σ(Z_0, …, Z_n)` is contained in the row history
`σ(V_0, …, V_n)`. -/
theorem partiel_natural_le_history (hM : IsGaltonWatsonModel P partielGWLaw V) (n : ℕ) :
    gwNaturalFiltration hM.measurable n ≤ partielRowHistory V n := by
  change MeasurableSpace.comap (ProSto.Markov.generalPathPrefix
    (fun ω n => gwGeneration V n ω) n) MeasurableSpace.pi ≤ _
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun i => ?_
  rw [MeasurableSpace.comap_comp]
  exact (partiel_gwGeneration_measurable_history V (by omega : i.val ≤ n)).comap_le

/-- Solution lines 462–463, conditional on the past: "à chaque génération où la
population vaut `k`, elle a une probabilité `2^{-k}` de s'éteindre dès la génération
suivante". For every event `A` of the past `σ(Z_0, …, Z_n)` (indeed of the larger
row history) contained in `{Z_n = k}`, `P(A ∩ {Z_{n+1} = 0}) = 2^{-k} P(A)`. -/
theorem partiel2627_gw_extinction_next_past (hM : IsGaltonWatsonModel P partielGWLaw V)
    (n k : ℕ) {A : Set Ω} (hA : MeasurableSet[partielRowHistory V n] A)
    (hAk : A ⊆ {ω | gwGeneration V n ω = k}) :
    P.real (A ∩ {ω | gwGeneration V (n + 1) ω = 0}) = (2⁻¹ : ℝ) ^ k * P.real A := by
  have hC : MeasurableSet {r : Row | galtonWatsonNextPopulation k r = 0} :=
    (galtonWatsonNextPopulation_measurable.comp (measurable_const.prodMk measurable_id))
      (measurableSet_singleton 0)
  have hset : A ∩ {ω | gwGeneration V (n + 1) ω = 0} =
      A ∩ V (n + 1) ⁻¹' {r | galtonWatsonNextPopulation k r = 0} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    refine and_congr_right fun hω => ?_
    have h1 : gwGeneration V n ω = k := hAk hω
    change galtonWatsonNextPopulation (gwGeneration V n ω) (V (n + 1) ω) = 0 ↔ _
    rw [h1]
  rw [hset, measureReal_def, partiel_history_indep hM hA hC, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, partiel_row_extinct_prob hM n k, mul_comm]

/-- Corollary of `partiel2627_gw_extinction_next_past` for events of the natural
filtration `σ(Z_0, …, Z_n)`. -/
theorem partiel2627_gw_extinction_next_natural (hM : IsGaltonWatsonModel P partielGWLaw V)
    (n k : ℕ) {A : Set Ω} (hA : MeasurableSet[gwNaturalFiltration hM.measurable n] A)
    (hAk : A ⊆ {ω | gwGeneration V n ω = k}) :
    P.real (A ∩ {ω | gwGeneration V (n + 1) ω = 0}) = (2⁻¹ : ℝ) ^ k * P.real A :=
  partiel2627_gw_extinction_next_past hM n k (partiel_natural_le_history hM n _ hA) hAk

/-- Solution lines 456–460: for all `N ≥ 0`, `k ≥ 1`, `r ≥ 1` (indeed every `r ≥ 0`),
`P(Z_N = Z_{N+1} = ⋯ = Z_{N+r} = k) ≤ (1 - 2^{-k})^r`. -/
theorem partiel2627_gw_stationary_bound (hM : IsGaltonWatsonModel P partielGWLaw V)
    (N k : ℕ) (hk : 1 ≤ k) (r : ℕ) :
    P.real {ω | ∀ i ≤ r, gwGeneration V (N + i) ω = k} ≤ (1 - (2⁻¹ : ℝ) ^ k) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    set E : Set Ω := {ω | ∀ i ≤ r, gwGeneration V (N + i) ω = k}
    have hE : MeasurableSet[partielRowHistory V (N + r)] E := by
      have : E = ⋂ i ∈ (Iic r : Set ℕ), {ω | gwGeneration V (N + i) ω = k} := by
        ext ω; simp [E]
      rw [this]
      exact MeasurableSet.biInter (to_countable _) fun i hi =>
        partiel_gwGeneration_measurable_history V (by simp at hi; omega)
          (measurableSet_singleton k)
    set C : Set Row := {r | galtonWatsonNextPopulation k r = 0}
    have hC : MeasurableSet C :=
      (galtonWatsonNextPopulation_measurable.comp (measurable_const.prodMk measurable_id))
        (measurableSet_singleton 0)
    have hsub : {ω | ∀ i ≤ r + 1, gwGeneration V (N + i) ω = k} ⊆ E ∩ V (N + r + 1) ⁻¹' Cᶜ := by
      intro ω hω
      refine ⟨fun i hi => hω i (by omega), ?_⟩
      have h1 : gwGeneration V (N + r) ω = k := hω r (by omega)
      have h2 : gwGeneration V (N + (r + 1)) ω = k := hω (r + 1) le_rfl
      change galtonWatsonNextPopulation (gwGeneration V (N + r) ω) (V (N + r + 1) ω) = k at h2
      rw [h1] at h2
      simp only [mem_preimage, mem_compl_iff, C, mem_ofPred_eq, h2]
      omega
    have hind := partiel_history_indep hM hE hC.compl
    have hcomp : P.real (V (N + r + 1) ⁻¹' Cᶜ) = 1 - (2⁻¹ : ℝ) ^ k := by
      rw [preimage_compl, probReal_compl_eq_one_sub ((hM.measurable _) hC),
        partiel_row_extinct_prob hM (N + r) k]
    have hnn : 0 ≤ 1 - (2⁻¹ : ℝ) ^ k := by
      have : (2⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    calc P.real {ω | ∀ i ≤ r + 1, gwGeneration V (N + i) ω = k}
        ≤ P.real (E ∩ V (N + r + 1) ⁻¹' Cᶜ) := measureReal_mono hsub
      _ = P.real E * (1 - (2⁻¹ : ℝ) ^ k) := by
        rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
          hcomp]
      _ ≤ (1 - (2⁻¹ : ℝ) ^ k) ^ r * (1 - (2⁻¹ : ℝ) ^ k) := mul_le_mul_of_nonneg_right ih hnn
      _ = (1 - (2⁻¹ : ℝ) ^ k) ^ (r + 1) := (pow_succ _ _).symm

/-- Solution lines 453–455: the nonnegative martingale `(Z_n)` converges almost surely
to a finite limit, and, being integer valued, it is almost surely stationary from
some rank on. -/
theorem partiel2627_gw_converges_stationary (hM : IsGaltonWatsonModel P partielGWLaw V) :
    (∀ᵐ ω ∂P, ∃ c : ℝ, Tendsto (fun n => gwRealPopulation V n ω) atTop (𝓝 c)) ∧
      ∀ᵐ ω ∂P, ∃ N k, ∀ n ≥ N, gwGeneration V n ω = k := by
  obtain ⟨hmart, hnn, hE⟩ := partiel2627_gw_martingale hM
  have hbdd : ∀ n, eLpNorm (gwRealPopulation V n) 1 P ≤ 1 := by
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm (hmart.integrable n).aestronglyMeasurable]
    have : ∫⁻ ω, ‖gwRealPopulation V n ω‖ₑ ∂P =
        ∫⁻ ω, ENNReal.ofReal (gwRealPopulation V n ω) ∂P :=
      lintegral_congr fun ω => Real.enorm_eq_ofReal (hnn n ω)
    rw [this, ← ofReal_integral_eq_lintegral_ofReal (hmart.integrable n)
      (ae_of_all _ (hnn n)), hE n, ENNReal.ofReal_one]
  have hconv := hmart.submartingale.ae_tendsto_limitProcess hbdd
  have h1 : ∀ᵐ ω ∂P, ∃ c : ℝ, Tendsto (fun n => gwRealPopulation V n ω) atTop (𝓝 c) := by
    filter_upwards [hconv] with ω hω
    exact ⟨_, hω⟩
  refine ⟨h1, ?_⟩
  filter_upwards [h1] with ω ⟨c, hc⟩
  exact partiel_nat_seq_stationary (u := fun n => gwGeneration V n ω) hc

/-- Solution lines 464–467: letting `r → ∞` and taking the countable union over `N`
and `k ≥ 1`, almost surely the population does not remain stationary at a positive
value; hence it almost surely reaches `0`, which is absorbing. -/
theorem partiel2627_gw_not_stationary_positive
    (hM : IsGaltonWatsonModel P partielGWLaw V) :
    (∀ N k, 1 ≤ k → P {ω | ∀ n ≥ N, gwGeneration V n ω = k} = 0) ∧
      (∀ᵐ ω ∂P, ¬ ∃ N k, 1 ≤ k ∧ ∀ n ≥ N, gwGeneration V n ω = k) ∧
      (∀ᵐ ω ∂P, ∃ n, gwGeneration V n ω = 0) ∧
      (∀ ω n, gwGeneration V n ω = 0 → ∀ m ≥ n, gwGeneration V m ω = 0) := by
  have hzero : ∀ N k, 1 ≤ k → P {ω | ∀ n ≥ N, gwGeneration V n ω = k} = 0 := by
    intro N k hk
    have hq : (1 - (2⁻¹ : ℝ) ^ k) < 1 := by
      have : 0 < (2⁻¹ : ℝ) ^ k := by positivity
      linarith
    have hq0 : 0 ≤ 1 - (2⁻¹ : ℝ) ^ k := by
      have : (2⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hle : ∀ r, P.real {ω | ∀ n ≥ N, gwGeneration V n ω = k} ≤
        (1 - (2⁻¹ : ℝ) ^ k) ^ r := fun r =>
      (measureReal_mono fun ω hω => by
        simp only [mem_ofPred_eq] at hω ⊢
        exact fun i _ => hω (N + i) (by omega)).trans
        (partiel2627_gw_stationary_bound hM N k hk r)
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq
    have h0 : P.real {ω | ∀ n ≥ N, gwGeneration V n ω = k} ≤ 0 :=
      ge_of_tendsto' hlim hle
    have := le_antisymm h0 measureReal_nonneg
    rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at this
  have hnot : ∀ᵐ ω ∂P, ¬ ∃ N k, 1 ≤ k ∧ ∀ n ≥ N, gwGeneration V n ω = k := by
    rw [ae_iff]
    simp only [not_not]
    have : {ω | ∃ N k, 1 ≤ k ∧ ∀ n ≥ N, gwGeneration V n ω = k} ⊆
        ⋃ N, ⋃ k, ⋃ (_ : 1 ≤ k), {ω | ∀ n ≥ N, gwGeneration V n ω = k} := by
      rintro ω ⟨N, k, hk, h⟩
      simp only [mem_iUnion]
      exact ⟨N, k, hk, h⟩
    refine measure_mono_null this ?_
    refine measure_iUnion_null fun N => measure_iUnion_null fun k => ?_
    exact measure_iUnion_null fun hk => hzero N k hk
  have habs : ∀ ω n, gwGeneration V n ω = 0 → ∀ m ≥ n, gwGeneration V m ω = 0 :=
    fun ω n h m hm => gwGeneration_absorbed V h m hm
  refine ⟨hzero, hnot, ?_, habs⟩
  filter_upwards [hnot, (partiel2627_gw_converges_stationary hM).2] with ω h1 h2
  obtain ⟨N, k, hk⟩ := h2
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact ⟨N, hk N le_rfl⟩
  · exact absurd ⟨N, k, hpos, hk⟩ h1

/-- Question 2 (lines 129–130): the process becomes extinct almost surely:
`T = inf {n : Z_n = 0} < ∞` a.s., i.e. a.s. there is `n` with `Z_n = 0`, and then
`Z_m = 0` for all `m ≥ n`. Proof along the solution (martingale convergence,
stationarity, branching bound), not through the existing generating-function proof. -/
theorem partiel2627_gw_q2 (hM : IsGaltonWatsonModel P partielGWLaw V) :
    (∀ᵐ ω ∂P, gwExtinctionTime V ω < ⊤) ∧
      ∀ᵐ ω ∂P, ∃ n, ∀ m ≥ n, gwGeneration V m ω = 0 := by
  obtain ⟨-, -, h3, h4⟩ := partiel2627_gw_not_stationary_positive hM
  refine ⟨?_, ?_⟩
  · filter_upwards [h3] with ω hω
    exact (gwExtinctionTime_lt_top_iff V ω).2 hω
  · filter_upwards [h3] with ω ⟨n, hn⟩
    exact ⟨n, h4 ω n hn⟩

end Model

end ProSto.Exams
