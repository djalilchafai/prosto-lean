import ProSto.Martingales.SourcePartiel2526ItoIsometry
import ProSto.Martingales.SourceWaldFormulas
import ProSto.Martingales.DoobStoppingSourceProcess
import ProSto.Martingales.WaldStoppedBracket
import ProSto.Martingales.WaldStoppedBracketMCT

/-!
# Partiel 2025/2026, exercise 3: Wald's formulas (questions 1–4 and solutions)

Source: `partiel-prosto-2025-2026.tex`, statement lines 195–219 (the commented
lines 206–207 are not part of the course and are not formalized), solution
lines 512–587.

Standing hypotheses: `(M_n)` is a square-integrable martingale for a
filtration `ℱ` on the original probability space, and `T : Ω → WithTop ℕ` is a
stopping time (the value `⊤` is allowed). `M^T` is `stoppedProcess M T`,
`M_T` is `stoppedValue M T`, `⟨M⟩` is the predictable bracket `obliqueBracket`
(with `⟨M⟩_0 = 0` and `Δ⟨M⟩_{k+1} = E((M_{k+1}-M_k)² | ℱ_k)`), and
`⟨M⟩^T = stoppedProcess ⟨M⟩ T`, `⟨M⟩_T = stoppedValue ⟨M⟩ T`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem partiel2526_exists_nat_of_le {t : WithTop ℕ} {n : ℕ} (h : t ≤ (n : WithTop ℕ)) :
    ∃ m : ℕ, m ≤ n ∧ t = (m : WithTop ℕ) := by
  induction t using WithTop.recTopCoe with
  | top => simp at h
  | coe m =>
    refine ⟨m, ?_, (Nat.cast_withTop m).symm⟩
    rw [Nat.cast_withTop] at h
    exact WithTop.coe_le_coe.mp h

theorem partiel2526_untopA_of_eq {t : WithTop ℕ} {m : ℕ} (hm : t = (m : WithTop ℕ)) :
    t.untopA = m := by
  subst hm
  simp only [Nat.cast_withTop]
  rfl

theorem partiel2526_stoppedValue_of_eq (M : ℕ → Ω → ℝ) {T : Ω → WithTop ℕ} {ω : Ω} {m : ℕ}
    (hm : T ω = (m : WithTop ℕ)) : stoppedValue M T ω = M m ω := by
  simp only [stoppedValue, hm, Nat.cast_withTop]
  rfl

theorem partiel2526_stoppingIntegrand_succ {T : Ω → WithTop ℕ} (k : ℕ) :
    sourceStoppingIntegrand T (k + 1) = {ω | (k : WithTop ℕ) < T ω}.indicator 1 := by
  funext ω
  simp only [sourceStoppingIntegrand, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  congr 1
  apply propext
  cases hT : T ω with
  | top => simp
  | coe t =>
    change ((k + 1 : ℕ) : WithTop ℕ) ≤ (t : WithTop ℕ) ↔ (k : WithTop ℕ) < (t : WithTop ℕ)
    norm_cast

theorem partiel2526_stoppingIntegrand_predictable (ℱ : Filtration ℕ mΩ) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime ℱ T) (k : ℕ) :
    StronglyMeasurable[ℱ k] (sourceStoppingIntegrand T (k + 1)) := by
  rw [partiel2526_stoppingIntegrand_succ]
  exact stronglyMeasurable_const.indicator (wald_survival_measurable ℱ hT k)

theorem partiel2526_stoppingIntegrand_bounded (T : Ω → WithTop ℕ) :
    ∃ C, ∀ k ω, |sourceStoppingIntegrand T k ω| ≤ C :=
  ⟨1, fun k ω => by unfold sourceStoppingIntegrand; split_ifs <;> norm_num⟩

theorem partiel2526_stoppingIntegrand_sq (T : Ω → WithTop ℕ) :
    (fun k ω => sourceStoppingIntegrand T k ω ^ 2) = sourceStoppingIntegrand T := by
  funext k ω; unfold sourceStoppingIntegrand; split_ifs <;> norm_num

/-! ## Question 1 (lines 200–201) and its solution (lines 515–526) -/

/-- Question 1: `M^T` is a square-integrable martingale. -/
theorem source_partiel2526_wald_stopped_L2_martingale [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    Martingale (stoppedProcess M T) ℱ μ ∧ ∀ n, MemLp (stoppedProcess M T n) 2 μ :=
  ⟨(doobStopping_source_stopped_process μ ℱ M T hT).1 hM, memLp_stoppedProcess hT hL2⟩

/-- Solution lines 515–521, corrected reading: `M²_{n∧T} = ∑_{k=0}^n M_k² 1_{T=k}
+ M_n² 1_{T>n} ≤ ∑_{k=0}^n M_k² + M_n²`, an integrable bound. (The printed
display has `M_n` instead of `M_n²` and starts the bound's sum at `k=1`; see
the counterexamples in `SourcePartiel2526WaldCounterexamples`.) -/
theorem source_partiel2526_wald_stopped_square_decomposition
    (M : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    stoppedProcess M T n ω ^ 2 =
      ∑ k ∈ Finset.range (n + 1), (if T ω = (k : WithTop ℕ) then M k ω ^ 2 else 0) +
        (if (n : WithTop ℕ) < T ω then M n ω ^ 2 else 0) ∧
    ∑ k ∈ Finset.range (n + 1), (if T ω = (k : WithTop ℕ) then M k ω ^ 2 else 0) +
        (if (n : WithTop ℕ) < T ω then M n ω ^ 2 else 0) ≤
      ∑ k ∈ Finset.range (n + 1), M k ω ^ 2 + M n ω ^ 2 := by
  constructor
  · by_cases h : (n : WithTop ℕ) < T ω
    · rw [ite_eq_left h, stoppedProcess_eq_of_le (u := M) (i := n) h.le, Finset.sum_eq_zero, zero_add]
      intro k hk
      rw [ite_eq_right]
      intro hTk
      rw [hTk] at h
      have h' : n < k := by exact_mod_cast h
      have := Finset.mem_range.mp hk
      omega
    · rw [ite_eq_right h]
      have hle : T ω ≤ (n : WithTop ℕ) := le_of_not_gt h
      obtain ⟨m, hmn, hm⟩ := partiel2526_exists_nat_of_le hle
      rw [stoppedProcess_eq_of_ge (u := M) (i := n) hle, add_zero, Finset.sum_eq_single m,
        partiel2526_untopA_of_eq hm, ite_eq_left hm]
      · intro k _ hkm
        rw [ite_eq_right]
        intro hTk
        rw [hm] at hTk
        exact hkm (by exact_mod_cast hTk.symm)
      · intro hm'
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hm'
  · gcongr with k hk
    · split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    · split_ifs
      · exact le_rfl
      · exact sq_nonneg _

theorem partiel2526_square_sum_integrable (M : ℕ → Ω → ℝ) (hL2 : ∀ n, MemLp (M n) 2 μ)
    (n : ℕ) : Integrable (fun ω => ∑ k ∈ Finset.range (n + 1), M k ω ^ 2 + M n ω ^ 2) μ :=
  (integrable_finsetSum _ fun k _ => (hL2 k).integrable_sq).add (hL2 n).integrable_sq

/-- Solution lines 522–524: `M_{T∧n}² ≤ max_{0≤k≤n} M_k² ≤ ∑_{k=0}^n M_k² ∈ L¹`. -/
theorem source_partiel2526_wald_stopped_square_max_bound
    (M : ℕ → Ω → ℝ) (hL2 : ∀ n, MemLp (M n) 2 μ) (T : Ω → WithTop ℕ) (n : ℕ) :
    (∀ ω, stoppedProcess M T n ω ^ 2 ≤
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => M k ω ^ 2)) ∧
    (∀ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => M k ω ^ 2) ≤
      ∑ k ∈ Finset.range (n + 1), M k ω ^ 2) ∧
    Integrable (fun ω => ∑ k ∈ Finset.range (n + 1), M k ω ^ 2) μ := by
  refine ⟨fun ω => ?_, fun ω => ?_, integrable_finsetSum _ fun k _ => (hL2 k).integrable_sq⟩
  · by_cases h : (n : WithTop ℕ) ≤ T ω
    · rw [stoppedProcess_eq_of_le (u := M) (i := n) h]
      exact Finset.le_sup' (fun k => M k ω ^ 2) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    · have hle : T ω ≤ (n : WithTop ℕ) := (le_of_not_ge h)
      obtain ⟨m, hmn, hm⟩ := partiel2526_exists_nat_of_le hle
      rw [stoppedProcess_eq_of_ge (u := M) (i := n) hle, partiel2526_untopA_of_eq hm]
      exact Finset.le_sup' (fun k => M k ω ^ 2) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))
  · exact Finset.sup'_le _ _ fun k hk =>
      Finset.single_le_sum (f := fun k => M k ω ^ 2) (fun j _ => sq_nonneg _) hk

/-- Solution lines 525–526: `M^T - M_0 = H·M` with `H_n = 1_{n≤T}`, a bounded
predictable process, so the previous exercise (question 1) applies: `H·M` is a
square-integrable martingale, hence so is `M^T = M_0 + H·M`. -/
theorem source_partiel2526_wald_stopped_as_transform [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    (∀ n ω, sourceStoppingIntegrand T n ω = if (n : WithTop ℕ) ≤ T ω then 1 else 0) ∧
    (∀ n ω, stoppedProcess M T n ω - M 0 ω = discreteTransform (sourceStoppingIntegrand T) M n ω) ∧
    (∀ k, StronglyMeasurable[ℱ k] (sourceStoppingIntegrand T (k + 1))) ∧
    (∃ C, ∀ k ω, |sourceStoppingIntegrand T k ω| ≤ C) ∧
    Martingale (discreteTransform (sourceStoppingIntegrand T) M) ℱ μ ∧
    (∀ n, MemLp (discreteTransform (sourceStoppingIntegrand T) M n) 2 μ) ∧
    Martingale (stoppedProcess M T) ℱ μ ∧ ∀ n, MemLp (stoppedProcess M T n) 2 μ := by
  have hpred := partiel2526_stoppingIntegrand_predictable ℱ hT
  have hbd := partiel2526_stoppingIntegrand_bounded T
  obtain ⟨hX, hXL2, -, -⟩ :=
    source_partiel2526_ito_transform_martingale ℱ M hM hL2 _ hpred hbd
  have hrep : ∀ n ω, stoppedProcess M T n ω - M 0 ω =
      discreteTransform (sourceStoppingIntegrand T) M n ω := fun n ω => by
    rw [source_stoppedProcess_eq_initial_transform]; ring
  have hsum : stoppedProcess M T = fun n => M 0 + discreteTransform (sourceStoppingIntegrand T) M n := by
    funext n ω; rw [Pi.add_apply, ← hrep]; ring
  refine ⟨fun _ _ => rfl, hrep, hpred, hbd, hX, hXL2, ?_, fun n => ?_⟩
  · rw [hsum]
    exact (martingale_const_fun ℱ μ (hM.stronglyAdapted 0) (hM.integrable 0)).add hX
  · rw [hsum]; exact (hL2 0).add (hXL2 n)

/-! ## Question 2 (line 202) and its solution (lines 528–553) -/

/-- Question 2: `⟨M^T⟩ = ⟨M⟩^T` (almost surely, at every time). -/
theorem source_partiel2526_wald_stopped_bracket (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    ∀ n, obliqueBracket ℱ μ (stoppedProcess M T) n =ᵐ[μ]
      stoppedProcess (obliqueBracket ℱ μ M) T n :=
  wald_stopped_bracket ℱ M hL2 hT

theorem partiel2526_obliqueBracket_zero (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) :
    obliqueBracket ℱ μ M 0 = 0 := by
  simp [obliqueBracket]

theorem partiel2526_stopped_bracket_predictable (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (n : ℕ) :
    StronglyMeasurable[ℱ n] (stoppedProcess (obliqueBracket ℱ μ M) T (n + 1)) := by
  have h : stoppedProcess (obliqueBracket ℱ μ M) T (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        {ω | (k : WithTop ℕ) < T ω}.indicator (obliqueBracketIncrement ℱ μ M k) := by
    funext ω
    rw [wald_stopped_sum_increment, Finset.sum_apply, partiel2526_obliqueBracket_zero,
      Pi.zero_apply, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Set.indicator]
    split_ifs
    · exact sourceFootnote_obliqueBracket_increment ℱ M k ω
    · rfl
  rw [h]
  refine Finset.stronglyMeasurable_sum _ fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (stronglyMeasurable_condExp.indicator (wald_survival_measurable ℱ hT k)).mono
    (ℱ.mono hkn)

/-- Solution lines 528–538: `M² - M_0² - ⟨M⟩` is a martingale, so is its stopped
process `M_{n∧T}² - M_{0∧T}² - ⟨M⟩_{n∧T}`; `M^T` is a square-integrable martingale
and `⟨M⟩^T` is predictable and null at `0`; hence (uniqueness of the increasing
process) `⟨M^T⟩ = ⟨M⟩^T`. -/
theorem source_partiel2526_wald_bracket_uniqueness_argument [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    Martingale (fun n ω => M n ω ^ 2 - M 0 ω ^ 2 - obliqueBracket ℱ μ M n ω) ℱ μ ∧
    Martingale (fun n ω => stoppedProcess M T n ω ^ 2 - stoppedProcess M T 0 ω ^ 2 -
      stoppedProcess (obliqueBracket ℱ μ M) T n ω) ℱ μ ∧
    (Martingale (stoppedProcess M T) ℱ μ ∧ ∀ n, MemLp (stoppedProcess M T n) 2 μ) ∧
    (∀ n, StronglyMeasurable[ℱ n] (stoppedProcess (obliqueBracket ℱ μ M) T (n + 1))) ∧
    stoppedProcess (obliqueBracket ℱ μ M) T 0 = 0 ∧
    ∀ n, obliqueBracket ℱ μ (stoppedProcess M T) n =ᵐ[μ]
      stoppedProcess (obliqueBracket ℱ μ M) T n := by
  have hQ := martingale_obliqueBracketCompensatedSquare ℱ M hM hL2
  have hQ' : (fun n ω => M n ω ^ 2 - M 0 ω ^ 2 - obliqueBracket ℱ μ M n ω) =
      obliqueBracketCompensatedSquare ℱ μ M := by
    funext n ω; simp only [obliqueBracketCompensatedSquare]; ring
  have h0 : stoppedProcess M T 0 = M 0 := by
    funext ω; exact stoppedProcess_eq_of_le (u := M) (i := 0) bot_le
  have hS : (fun n ω => stoppedProcess M T n ω ^ 2 - stoppedProcess M T 0 ω ^ 2 -
      stoppedProcess (obliqueBracket ℱ μ M) T n ω) =
      stoppedProcess (obliqueBracketCompensatedSquare ℱ μ M) T := by
    funext n ω; rw [h0]; simp only [stoppedProcess, obliqueBracketCompensatedSquare]; ring
  refine ⟨hQ' ▸ hQ, ?_, source_partiel2526_wald_stopped_L2_martingale ℱ M hM hL2 hT,
    partiel2526_stopped_bracket_predictable ℱ M hT, ?_, wald_stopped_bracket ℱ M hL2 hT⟩
  · rw [hS]; exact (doobStopping_source_stopped_process μ ℱ _ T hT).1 hQ
  · funext ω
    rw [stoppedProcess_eq_of_le (u := obliqueBracket ℱ μ M) (i := 0) bot_le,
      partiel2526_obliqueBracket_zero]

/-- Solution lines 540–542: with `H_n = 1_{T≥n}`, `M^T - M_0 = H·M` (whose almost
sure limit is `M_T - M_0` when `T < ∞` a.s.), `H² = H`, and the previous
exercise gives `⟨M^T⟩ = ⟨H·M⟩ = H²·⟨M⟩ = H·⟨M⟩ = ⟨M⟩^T`. -/
theorem source_partiel2526_wald_bracket_via_transform [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    (∀ n ω, stoppedProcess M T n ω - M 0 ω =
      discreteTransform (sourceStoppingIntegrand T) M n ω) ∧
    ((∀ᵐ ω ∂μ, T ω ≠ ⊤) → ∀ᵐ ω ∂μ, Tendsto
      (fun n => discreteTransform (sourceStoppingIntegrand T) M n ω) atTop
      (𝓝 (stoppedValue M T ω - M 0 ω))) ∧
    (fun k ω => sourceStoppingIntegrand T k ω ^ 2) = sourceStoppingIntegrand T ∧
    (∀ n, obliqueBracket ℱ μ (stoppedProcess M T) n =
      obliqueBracket ℱ μ (discreteTransform (sourceStoppingIntegrand T) M) n) ∧
    (∀ n, obliqueBracket ℱ μ (discreteTransform (sourceStoppingIntegrand T) M) n =ᵐ[μ]
      discreteTransform (fun k ω => sourceStoppingIntegrand T k ω ^ 2)
        (obliqueBracket ℱ μ M) n) ∧
    (∀ n, discreteTransform (sourceStoppingIntegrand T) (obliqueBracket ℱ μ M) n =
      stoppedProcess (obliqueBracket ℱ μ M) T n) ∧
    ∀ n, obliqueBracket ℱ μ (stoppedProcess M T) n =ᵐ[μ]
      stoppedProcess (obliqueBracket ℱ μ M) T n := by
  have hpred := partiel2526_stoppingIntegrand_predictable ℱ hT
  have hbd := partiel2526_stoppingIntegrand_bounded T
  obtain ⟨-, hbr, -, -⟩ := source_partiel2526_ito_bracket ℱ M hM hL2 _ hpred hbd
  have hrep : ∀ n ω, stoppedProcess M T n ω - M 0 ω =
      discreteTransform (sourceStoppingIntegrand T) M n ω := fun n ω => by
    rw [source_stoppedProcess_eq_initial_transform]; ring
  have hsame : ∀ n, obliqueBracket ℱ μ (stoppedProcess M T) n =
      obliqueBracket ℱ μ (discreteTransform (sourceStoppingIntegrand T) M) n := fun n => by
    simp only [obliqueBracket, obliqueBracketIncrement]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    funext ω
    rw [← hrep, ← hrep]; ring
  have hB : ∀ n, discreteTransform (sourceStoppingIntegrand T) (obliqueBracket ℱ μ M) n =
      stoppedProcess (obliqueBracket ℱ μ M) T n := fun n => by
    funext ω
    rw [source_stoppedProcess_eq_initial_transform, partiel2526_obliqueBracket_zero,
      Pi.zero_apply, zero_add]
  refine ⟨hrep, fun hTfin => ?_, partiel2526_stoppingIntegrand_sq T, hsame, hbr, hB,
    wald_stopped_bracket ℱ M hL2 hT⟩
  filter_upwards [hTfin] with ω hω
  refine ((wald_stoppedProcess_tendsto M hω).sub_const (M 0 ω)).congr fun n => ?_
  exact hrep n ω

/-- Solution lines 544–547, literal reading: `E(M_{T∧k} - M_{T∧(k-1)} | ℱ_{k-1}) =
1_{T≤k-1} E(M_k - M_{k-1} | ℱ_{k-1})` (index shifted: `k-1 ↦ k`); both sides
vanish almost surely since `M` and `M^T` are martingales. The intended squared
identity holds with the survival indicator `1_{T>k-1} = 1_{T≥k}`:
`E((M_{T∧k}-M_{T∧(k-1)})² | ℱ_{k-1}) = 1_{T≥k} Δ⟨M⟩_k`. -/
theorem source_partiel2526_wald_stopped_increment_condExp [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (k : ℕ) :
    μ[fun ω => stoppedProcess M T (k + 1) ω - stoppedProcess M T k ω | ℱ k] =ᵐ[μ]
      {ω | T ω ≤ (k : WithTop ℕ)}.indicator (μ[fun ω => M (k + 1) ω - M k ω | ℱ k]) ∧
    μ[fun ω => stoppedProcess M T (k + 1) ω - stoppedProcess M T k ω | ℱ k] =ᵐ[μ] 0 ∧
    obliqueBracketIncrement ℱ μ (stoppedProcess M T) k =ᵐ[μ]
      {ω | (k : WithTop ℕ) < T ω}.indicator (obliqueBracketIncrement ℱ μ M k) := by
  have hMT := (source_partiel2526_wald_stopped_L2_martingale ℱ M hM hL2 hT).1
  have h1 := partiel2526_condExp_increment_zero ℱ _ hMT k
  have h2 := partiel2526_condExp_increment_zero ℱ M hM k
  refine ⟨?_, h1, wald_stopped_bracket_increment ℱ M hL2 hT k⟩
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [hω1]
  simp [Set.indicator, hω2]

/-! ## Question 3 (lines 203–205) and its solution (lines 554–576) -/

/-- Question 3: if `T < ∞` a.s. and `⟨M⟩_T ∈ L¹`, then `M_T ∈ L²` and
`M_{T∧n} → M_T` in `L²`. -/
theorem source_partiel2526_wald_L2_limit [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hTfin : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hBracket : Integrable (stoppedValue (obliqueBracket ℱ μ M) T) μ) :
    MemLp (stoppedValue M T) 2 μ ∧
    Tendsto (fun n => eLpNorm (stoppedProcess M T n - stoppedValue M T) 2 μ) atTop (𝓝 0) := by
  obtain ⟨h1, h2, -⟩ := wald_source_convergence_and_formulas ℱ M hM hL2 hT hTfin hBracket
  exact ⟨h1, h2⟩

theorem partiel2526_martingale_increment_sq [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Martingale X ℱ μ)
    (hL2 : ∀ n, MemLp (X n) 2 μ) {m n : ℕ} (hmn : m ≤ n) :
    ∫ ω, (X n ω - X m ω) ^ 2 ∂μ = ∫ ω, X n ω ^ 2 ∂μ - ∫ ω, X m ω ^ 2 ∂μ := by
  have hprod : ∫ ω, X m ω * X n ω ∂μ = ∫ ω, X m ω ^ 2 ∂μ := by
    have hint : Integrable (X m * X n) μ := (hL2 m).integrable_mul (hL2 n)
    have hpull := condExp_mul_of_stronglyMeasurable_left (hX.stronglyAdapted m) hint
      (hX.integrable n)
    calc ∫ ω, X m ω * X n ω ∂μ = ∫ ω, (μ[X m * X n | ℱ m]) ω ∂μ :=
          (integral_condExp (ℱ.le m)).symm
      _ = ∫ ω, X m ω * X m ω ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hpull, hX.condExp_ae_eq hmn] with ω h1 h2
          rw [h1, Pi.mul_apply, h2]
      _ = ∫ ω, X m ω ^ 2 ∂μ := by congr 1; funext ω; ring
  have hexp : (fun ω => (X n ω - X m ω) ^ 2) =
      fun ω => X n ω ^ 2 - 2 * (X m ω * X n ω) + X m ω ^ 2 := by funext ω; ring
  have i0 : Integrable (fun ω => 2 * (X m ω * X n ω)) μ :=
    ((hL2 m).integrable_mul (hL2 n)).const_mul 2
  have i1 : Integrable (fun ω => X n ω ^ 2 - 2 * (X m ω * X n ω)) μ :=
    (hL2 n).integrable_sq.sub i0
  rw [hexp, integral_add i1 (hL2 m).integrable_sq, integral_sub (hL2 n).integrable_sq i0,
    integral_const_mul, hprod]
  ring

/-- Solution lines 554–563: for `0 ≤ m ≤ n`,
`E((M_{T∧n}-M_{T∧m})²) = E(M_{T∧n}²-M_{T∧m}²) = E(⟨M^T⟩_n-⟨M^T⟩_m)
= E(⟨M⟩_{T∧n}-⟨M⟩_{T∧m})`, all integrands being integrable. -/
theorem source_partiel2526_wald_stopped_increment_energy [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    {m n : ℕ} (hmn : m ≤ n) :
    (∀ k, Integrable (obliqueBracket ℱ μ (stoppedProcess M T) k) μ) ∧
    (∀ k, Integrable (stoppedProcess (obliqueBracket ℱ μ M) T k) μ) ∧
    ∫ ω, (stoppedProcess M T n ω - stoppedProcess M T m ω) ^ 2 ∂μ =
      ∫ ω, (stoppedProcess M T n ω ^ 2 - stoppedProcess M T m ω ^ 2) ∂μ ∧
    ∫ ω, (stoppedProcess M T n ω ^ 2 - stoppedProcess M T m ω ^ 2) ∂μ =
      ∫ ω, (obliqueBracket ℱ μ (stoppedProcess M T) n ω -
        obliqueBracket ℱ μ (stoppedProcess M T) m ω) ∂μ ∧
    ∫ ω, (obliqueBracket ℱ μ (stoppedProcess M T) n ω -
        obliqueBracket ℱ μ (stoppedProcess M T) m ω) ∂μ =
      ∫ ω, (stoppedProcess (obliqueBracket ℱ μ M) T n ω -
        stoppedProcess (obliqueBracket ℱ μ M) T m ω) ∂μ := by
  obtain ⟨hW, hWL2⟩ := source_partiel2526_wald_stopped_L2_martingale ℱ M hM hL2 hT
  have hbi : ∀ k, Integrable (obliqueBracket ℱ μ (stoppedProcess M T) k) μ :=
    wald_integrable_finite_bracket ℱ (stoppedProcess M T)
  have hbi' : ∀ k, Integrable (stoppedProcess (obliqueBracket ℱ μ M) T k) μ := fun k =>
    (hbi k).congr (wald_stopped_bracket ℱ M hL2 hT k)
  refine ⟨hbi, hbi', ?_, ?_, ?_⟩
  · rw [partiel2526_martingale_increment_sq ℱ _ hW hWL2 hmn,
      integral_sub (hWL2 n).integrable_sq (hWL2 m).integrable_sq]
  · rw [integral_sub (hWL2 n).integrable_sq (hWL2 m).integrable_sq,
      integral_sub (hbi n) (hbi m),
      integral_obliqueBracket_eq_secondMoment_sub ℱ _ hW hWL2 n,
      integral_obliqueBracket_eq_secondMoment_sub ℱ _ hW hWL2 m]
    ring
  · refine integral_congr_ae ?_
    filter_upwards [wald_stopped_bracket ℱ M hL2 hT n, wald_stopped_bracket ℱ M hL2 hT m]
      with ω h1 h2
    rw [h1, h2]

/-- Solution lines 564–570: `0 ≤ ⟨M⟩_{T∧n} ↗ ⟨M⟩_T` a.s., so by monotone convergence
`E(⟨M⟩_{T∧n}) ↗ E(⟨M⟩_T) < ∞`, the differences `E(⟨M⟩_{T∧n}-⟨M⟩_{T∧m})` tend to
`0`, and `M^T` is Cauchy in `L²`. -/
theorem source_partiel2526_wald_stopped_cauchy [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hTfin : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hBracket : Integrable (stoppedValue (obliqueBracket ℱ μ M) T) μ) :
    (∀ᵐ ω ∂μ, 0 ≤ stoppedProcess (obliqueBracket ℱ μ M) T 0 ω ∧
      Monotone (fun n => stoppedProcess (obliqueBracket ℱ μ M) T n ω) ∧
      Tendsto (fun n => stoppedProcess (obliqueBracket ℱ μ M) T n ω) atTop
        (𝓝 (stoppedValue (obliqueBracket ℱ μ M) T ω))) ∧
    Tendsto (fun n => ∫ ω, stoppedProcess (obliqueBracket ℱ μ M) T n ω ∂μ) atTop
      (𝓝 (∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ)) ∧
    Monotone (fun n => ∫ ω, stoppedProcess (obliqueBracket ℱ μ M) T n ω ∂μ) ∧
    (∀ ε > 0, ∃ N, ∀ m n, N ≤ m → m ≤ n →
      ∫ ω, (stoppedProcess (obliqueBracket ℱ μ M) T n ω -
        stoppedProcess (obliqueBracket ℱ μ M) T m ω) ∂μ < ε) ∧
    (∀ ε > 0, ∃ N, ∀ m n, N ≤ m → m ≤ n →
      ∫ ω, (stoppedProcess M T n ω - stoppedProcess M T m ω) ^ 2 ∂μ < ε) := by
  have hmct := wald_stopped_bracket_mct ℱ M hL2 hT hTfin hBracket
  have hbi' : ∀ k, Integrable (stoppedProcess (obliqueBracket ℱ μ M) T k) μ := fun k =>
    (source_partiel2526_wald_stopped_increment_energy ℱ M hM hL2 hT (le_refl k)).2.1 k
  have hmono : Monotone (fun n => ∫ ω, stoppedProcess (obliqueBracket ℱ μ M) T n ω ∂μ) :=
    fun i j hij => integral_mono_ae (hbi' i) (hbi' j)
      ((wald_stopped_bracket_monotone (μ := μ) ℱ M T).mono fun ω hω => hω hij)
  have hcauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → m ≤ n →
      ∫ ω, (stoppedProcess (obliqueBracket ℱ μ M) T n ω -
        stoppedProcess (obliqueBracket ℱ μ M) T m ω) ∂μ < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hmct.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun m n hm hmn => ?_⟩
    rw [integral_sub (hbi' n) (hbi' m)]
    have h1 := hN n (hm.trans hmn)
    have h2 := hN m hm
    rw [Real.dist_eq] at h1 h2
    linarith [abs_lt.mp h1, abs_lt.mp h2]
  refine ⟨?_, hmct, hmono, hcauchy, fun ε hε => ?_⟩
  · filter_upwards [wald_stopped_bracket_monotone (μ := μ) ℱ M T, hTfin] with ω hm ht
    refine ⟨?_, hm, wald_stoppedProcess_tendsto _ ht⟩
    rw [stoppedProcess_eq_of_le (u := obliqueBracket ℱ μ M) (i := 0) bot_le,
      partiel2526_obliqueBracket_zero, Pi.zero_apply]
  · obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m n hm hmn => ?_⟩
    obtain ⟨-, -, e1, e2, e3⟩ :=
      source_partiel2526_wald_stopped_increment_energy ℱ M hM hL2 hT hmn
    rw [e1, e2, e3]
    exact hN m n hm hmn

/-- Solution lines 571–573: `M^T` converges in `L²` and in `L¹`; since
`M_{T∧n} → M_T` almost surely, `M_T ∈ L²` and `M_{T∧n} → M_T` in `L²` and in `L¹`. -/
theorem source_partiel2526_wald_stopped_limits [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hTfin : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hBracket : Integrable (stoppedValue (obliqueBracket ℱ μ M) T) μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => stoppedProcess M T n ω) atTop (𝓝 (stoppedValue M T ω))) ∧
    MemLp (stoppedValue M T) 2 μ ∧
    Tendsto (fun n => eLpNorm (stoppedProcess M T n - stoppedValue M T) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (stoppedProcess M T n - stoppedValue M T) 1 μ) atTop (𝓝 0) := by
  obtain ⟨h1, h2, h3, -⟩ := wald_source_convergence_and_formulas ℱ M hM hL2 hT hTfin hBracket
  exact ⟨hTfin.mono fun ω hω => wald_stoppedProcess_tendsto M hω, h1, h2, h3⟩

/-- Solution lines 575–576: `⟨M^T⟩_n → ⟨M⟩_T` a.s. with `⟨M⟩_T ∈ L¹`, so the
martingale `M^T` is bounded in `L²` (`E(M_{T∧n}²) ≤ E(M_0²) + E(⟨M⟩_T)`), and it
converges almost surely and in `L²` to `M_T`. -/
theorem source_partiel2526_wald_L2_bounded_route [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hTfin : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hBracket : Integrable (stoppedValue (obliqueBracket ℱ μ M) T) μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => obliqueBracket ℱ μ (stoppedProcess M T) n ω) atTop
      (𝓝 (stoppedValue (obliqueBracket ℱ μ M) T ω))) ∧
    (∀ n, ∫ ω, stoppedProcess M T n ω ^ 2 ∂μ ≤
      ∫ ω, M 0 ω ^ 2 ∂μ + ∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n => stoppedProcess M T n ω) atTop (𝓝 (stoppedValue M T ω))) ∧
    Tendsto (fun n => eLpNorm (stoppedProcess M T n - stoppedValue M T) 2 μ) atTop (𝓝 0) := by
  obtain ⟨-, h2, -⟩ := wald_source_convergence_and_formulas ℱ M hM hL2 hT hTfin hBracket
  have hbi' : ∀ k, Integrable (stoppedProcess (obliqueBracket ℱ μ M) T k) μ := fun k =>
    (source_partiel2526_wald_stopped_increment_energy ℱ M hM hL2 hT (le_refl k)).2.1 k
  refine ⟨?_, fun n => ?_, hTfin.mono fun ω hω => wald_stoppedProcess_tendsto M hω, h2⟩
  · filter_upwards [ae_all_iff.mpr (wald_stopped_bracket ℱ M hL2 hT), hTfin] with ω hω ht
    exact (wald_stoppedProcess_tendsto _ ht).congr fun n => (hω n).symm
  · rw [wald_stopped_second_moment ℱ M hM hL2 hT n]
    have := integral_mono_ae (hbi' n) hBracket (wald_stopped_bracket_le_terminal ℱ M hTfin n)
    linarith

/-! ## Question 4 (lines 208–214) and its solution (lines 577–587) -/

/-- Question 4: if `T < ∞` a.s. and `⟨M⟩_T ∈ L¹` then `E(M_T) = E(M_0)`,
`E(M_T²) = E(M_0²) + E(⟨M⟩_T)` and `Var(M_T) = Var(M_0) + E(⟨M⟩_T)` (with
`M_T ∈ L²`, so every expectation is a genuine integral). -/
theorem source_partiel2526_wald_formulas [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hTfin : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hBracket : Integrable (stoppedValue (obliqueBracket ℱ μ M) T) μ) :
    MemLp (stoppedValue M T) 2 μ ∧
    (∫ ω, stoppedValue M T ω ∂μ) = (∫ ω, M 0 ω ∂μ) ∧
    (∫ ω, stoppedValue M T ω ^ 2 ∂μ) = (∫ ω, M 0 ω ^ 2 ∂μ) +
      (∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ) ∧
    variance (stoppedValue M T) μ =
      variance (M 0) μ + (∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ) :=
  wald_source ℱ M hM hL2 hT hTfin hBracket

theorem partiel2526_sq_L1_of_L2 (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) (hX : ∀ n, MemLp (X n) 2 μ)
    (hY : MemLp Y 2 μ) (h : Tendsto (fun n => eLpNorm (X n - Y) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun ω => X n ω ^ 2 - Y ω ^ 2) 1 μ) atTop (𝓝 0) := by
  set K := eLpNorm (fun ω => 2 * Y ω) 2 μ with hKdef
  have hK : K ≠ ⊤ := (hY.const_mul 2).eLpNorm_ne_top
  have hbound : ∀ n, eLpNorm (fun ω => X n ω ^ 2 - Y ω ^ 2) 1 μ ≤
      eLpNorm (X n - Y) 2 μ * (eLpNorm (X n - Y) 2 μ + K) := by
    intro n
    have hfac : (fun ω => X n ω ^ 2 - Y ω ^ 2) =
        fun ω => (X n - Y) ω * ((X n - Y) ω + 2 * Y ω) := by
      funext ω; simp only [Pi.sub_apply]; ring
    rw [hfac]
    have hd := (hX n).sub hY
    have hs : eLpNorm (fun ω => (X n - Y) ω + 2 * Y ω) 2 μ ≤ eLpNorm (X n - Y) 2 μ + K :=
      eLpNorm_add_le (f := X n - Y) (g := fun ω => 2 * Y ω) (by norm_num)
    calc eLpNorm (fun ω => (X n - Y) ω * ((X n - Y) ω + 2 * Y ω)) 1 μ
        ≤ ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm (X n - Y) 2 μ *
            eLpNorm (fun ω => (X n - Y) ω + 2 * Y ω) 2 μ :=
          eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun a b : ℝ => a * b) 1 continuous_mul
            hd.aestronglyMeasurable (hd.add (hY.const_mul 2)).aestronglyMeasurable
            (ae_of_all _ fun ω => by simp [norm_mul])
      _ ≤ eLpNorm (X n - Y) 2 μ * (eLpNorm (X n - Y) 2 μ + K) := by
          rw [ENNReal.coe_one, one_mul]
          exact mul_le_mul_right hs _
  have hlim : Tendsto (fun n => eLpNorm (X n - Y) 2 μ * (eLpNorm (X n - Y) 2 μ + K))
      atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul h (Or.inr (by simpa using hK)) (h.add tendsto_const_nhds)
      (Or.inr ENNReal.zero_ne_top)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) hbound

theorem partiel2526_eLpNorm_one_of_nonneg {f : Ω → ℝ} (hf : Integrable f μ)
    (hnn : 0 ≤ᵐ[μ] f) : eLpNorm f 1 μ = ENNReal.ofReal (∫ ω, f ω ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm, ofReal_integral_eq_lintegral_ofReal hf hnn]
  · refine lintegral_congr_ae ?_
    filter_upwards [hnn] with ω hω
    exact Real.eNorm_of_nonneg hω
  all_goals exact hf.aestronglyMeasurable

/-- Solution lines 577–587, corrected reading (the printed text calls
`(M^T)² - M_0² - ⟨M⟩^T` a *square-integrable* martingale and gives its `L¹`
limit as `M_T² - ⟨M⟩_T`; see `SourcePartiel2526WaldCounterexamples`):
`E(M_{T∧n}) = E(M_0)` for all `n`, `E(M_{T∧n}) → E(M_T)`, so `E(M_T) = E(M_0)`;
`(M^T)² - M_0² - ⟨M⟩^T = (M^T)² - M_0² - ⟨M^T⟩` is an (integrable) martingale
converging in `L¹` to `M_T² - M_0² - ⟨M⟩_T`, whence `E(M_T²) = E(M_0²) + E(⟨M⟩_T)`;
subtracting `E(M_T)² = E(M_0)²` gives `Var(M_T) = Var(M_0) + E(⟨M⟩_T)`. -/
theorem source_partiel2526_wald_formulas_proof [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hTfin : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hBracket : Integrable (stoppedValue (obliqueBracket ℱ μ M) T) μ) :
    (∀ n, ∫ ω, stoppedProcess M T n ω ∂μ = ∫ ω, M 0 ω ∂μ) ∧
    Tendsto (fun n => ∫ ω, stoppedProcess M T n ω ∂μ) atTop
      (𝓝 (∫ ω, stoppedValue M T ω ∂μ)) ∧
    (∫ ω, stoppedValue M T ω ∂μ) = (∫ ω, M 0 ω ∂μ) ∧
    Martingale (fun n ω => stoppedProcess M T n ω ^ 2 - M 0 ω ^ 2 -
      stoppedProcess (obliqueBracket ℱ μ M) T n ω) ℱ μ ∧
    (∀ n, (fun ω => stoppedProcess M T n ω ^ 2 - M 0 ω ^ 2 -
      stoppedProcess (obliqueBracket ℱ μ M) T n ω) =ᵐ[μ]
      fun ω => stoppedProcess M T n ω ^ 2 - M 0 ω ^ 2 -
        obliqueBracket ℱ μ (stoppedProcess M T) n ω) ∧
    Tendsto (fun n => eLpNorm (fun ω =>
      (stoppedProcess M T n ω ^ 2 - M 0 ω ^ 2 - stoppedProcess (obliqueBracket ℱ μ M) T n ω) -
      (stoppedValue M T ω ^ 2 - M 0 ω ^ 2 - stoppedValue (obliqueBracket ℱ μ M) T ω)) 1 μ)
      atTop (𝓝 0) ∧
    (∫ ω, stoppedValue M T ω ^ 2 ∂μ) = (∫ ω, M 0 ω ^ 2 ∂μ) +
      (∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ) ∧
    (∫ ω, stoppedValue M T ω ∂μ) ^ 2 = (∫ ω, M 0 ω ∂μ) ^ 2 ∧
    variance (stoppedValue M T) μ =
      variance (M 0) μ + (∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ) := by
  obtain ⟨hTL2, h2, -, hmean, hsecond, hvar⟩ :=
    wald_source_convergence_and_formulas ℱ M hM hL2 hT hTfin hBracket
  obtain ⟨-, hE, -⟩ := source_wald_proof_steps ℱ M hM hL2 hT hTfin hBracket
  obtain ⟨-, hmart, ⟨-, hWL2⟩, -, -, hbr⟩ :=
    source_partiel2526_wald_bracket_uniqueness_argument ℱ M hM hL2 hT
  have h0 : stoppedProcess M T 0 = M 0 := by
    funext ω; exact stoppedProcess_eq_of_le (u := M) (i := 0) bot_le
  rw [h0] at hmart
  have hbi' : ∀ k, Integrable (stoppedProcess (obliqueBracket ℱ μ M) T k) μ := fun k =>
    (source_partiel2526_wald_stopped_increment_energy ℱ M hM hL2 hT (le_refl k)).2.1 k
  -- L¹ convergence
  have hsq := partiel2526_sq_L1_of_L2 (stoppedProcess M T) (stoppedValue M T) hWL2 hTL2 h2
  have hbl : Tendsto (fun n => eLpNorm (fun ω => stoppedValue (obliqueBracket ℱ μ M) T ω -
      stoppedProcess (obliqueBracket ℱ μ M) T n ω) 1 μ) atTop (𝓝 0) := by
    have hmct := wald_stopped_bracket_mct ℱ M hL2 hT hTfin hBracket
    have heq : ∀ n, eLpNorm (fun ω => stoppedValue (obliqueBracket ℱ μ M) T ω -
        stoppedProcess (obliqueBracket ℱ μ M) T n ω) 1 μ =
        ENNReal.ofReal ((∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ) -
          ∫ ω, stoppedProcess (obliqueBracket ℱ μ M) T n ω ∂μ) := fun n => by
      change eLpNorm (stoppedValue (obliqueBracket ℱ μ M) T -
        stoppedProcess (obliqueBracket ℱ μ M) T n) 1 μ = _
      rw [partiel2526_eLpNorm_one_of_nonneg (hBracket.sub (hbi' n))]
      · congr 1; exact integral_sub hBracket (hbi' n)
      filter_upwards [wald_stopped_bracket_le_terminal ℱ M hTfin n] with ω hω
      simp only [Pi.zero_apply, Pi.sub_apply, sub_nonneg]
      exact hω
    simp only [heq]
    have := ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := ∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ)).sub hmct)
    simpa using this
  have hL1 : Tendsto (fun n => eLpNorm (fun ω =>
      (stoppedProcess M T n ω ^ 2 - M 0 ω ^ 2 - stoppedProcess (obliqueBracket ℱ μ M) T n ω) -
      (stoppedValue M T ω ^ 2 - M 0 ω ^ 2 - stoppedValue (obliqueBracket ℱ μ M) T ω)) 1 μ)
      atTop (𝓝 0) := by
    have hb : ∀ n, eLpNorm (fun ω =>
        (stoppedProcess M T n ω ^ 2 - M 0 ω ^ 2 - stoppedProcess (obliqueBracket ℱ μ M) T n ω) -
        (stoppedValue M T ω ^ 2 - M 0 ω ^ 2 - stoppedValue (obliqueBracket ℱ μ M) T ω)) 1 μ ≤
        eLpNorm (fun ω => stoppedProcess M T n ω ^ 2 - stoppedValue M T ω ^ 2) 1 μ +
        eLpNorm (fun ω => stoppedValue (obliqueBracket ℱ μ M) T ω -
          stoppedProcess (obliqueBracket ℱ μ M) T n ω) 1 μ := fun n => by
      have hfun : (fun ω =>
          (stoppedProcess M T n ω ^ 2 - M 0 ω ^ 2 - stoppedProcess (obliqueBracket ℱ μ M) T n ω) -
          (stoppedValue M T ω ^ 2 - M 0 ω ^ 2 - stoppedValue (obliqueBracket ℱ μ M) T ω)) =
          (fun ω => stoppedProcess M T n ω ^ 2 - stoppedValue M T ω ^ 2) +
          (fun ω => stoppedValue (obliqueBracket ℱ μ M) T ω -
            stoppedProcess (obliqueBracket ℱ μ M) T n ω) := by
        funext ω; simp only [Pi.add_apply]; ring
      rw [hfun]
      exact eLpNorm_add_le le_rfl
    have := hsq.add hbl
    rw [add_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
      (fun _ => bot_le) hb
  refine ⟨hE, tendsto_const_nhds.congr fun n => ?_, hmean, hmart,
    fun n => ?_, hL1, hsecond, by rw [hmean], hvar⟩
  · rw [hE n, hmean]
  · filter_upwards [hbr n] with ω hω
    rw [hω]

end ProSto.Martingales
