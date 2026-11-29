import ProSto.Martingales.SourcePartiel2425FiniteBracketConvergence
import ProSto.Martingales.WaldStoppedBracketMCT

/-!
# Partiel 2024–2025, exercise 4, part 2: convergence iff finite bracket

Source: `partiel-prosto-2024-2025.tex`, exercise "Raffinement de l'étude de la
convergence des martingales de carré intégrable", question 2 (lines 235–246)
and its solution (lines 547–575).

Standing model as in part 1, plus the hypothesis `C := E(sup_{n≥1} (ΔM)_n²) < ∞`,
stated as `∫⁻ ⨆ n, ofReal ((M_{n+1}-M_n)²) < ∞`. `S_a = inf{n : M_n² > a}` is
Mathlib's `hittingAfter` of `n ↦ M_n²` in `(a, ∞)` from `0` (`⊤` if never).
`M_{S_a}` and `M_{S_a-1}` are `M` evaluated at `untopA (S_a)` and `untopA (S_a) - 1`,
only used on `{1 ≤ S_a < ∞}`; `⟨M⟩_{S_a}` is `⟨M⟩_∞` on `{S_a = ∞}`.

Two printed steps of the solution are false as written (pointwise use of the
expectation `C`, and a wrong partition of `E(M²_{S_a∧n})`); they are refuted on
an explicit two-point martingale and their corrected versions are proved.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- `S_a := inf{n ∈ ℕ : M_n² > a}`. -/
noncomputable def partiel2425S (M : ℕ → Ω → ℝ) (a : ℝ) : Ω → WithTop ℕ :=
  hittingAfter (fun n ω => M n ω ^ 2) (Set.Ioi a) 0

/-- The jump `|M²_{S} - M²_{S-1}|` (meaningful on `{1 ≤ S < ∞}`). -/
noncomputable def partiel2425Jump (M : ℕ → Ω → ℝ) (S : Ω → WithTop ℕ) (ω : Ω) : ℝ :=
  |M (S ω).untopA ω ^ 2 - M ((S ω).untopA - 1) ω ^ 2|

/-- `⟨M⟩_{S}` as an extended value: `⟨M⟩_∞` on `{S = ∞}`. -/
noncomputable def partiel2425BracketAt (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (M : ℕ → Ω → ℝ) (S : Ω → WithTop ℕ) (ω : Ω) : ℝ≥0∞ :=
  if S ω = ⊤ then obliqueBracketInfinity (μ := μ) ℱ M ω
  else ENNReal.ofReal (obliqueBracket ℱ μ M (S ω).untopA ω)

theorem partiel2425_untopA_coe (j : ℕ) : ((j : WithTop ℕ)).untopA = j := rfl

theorem partiel2425_withTop_cases (x : WithTop ℕ) : x = ⊤ ∨ ∃ j : ℕ, x = (j : WithTop ℕ) := by
  cases x with
  | top => exact Or.inl rfl
  | coe j => exact Or.inr ⟨j, rfl⟩

/-- Definition of `S_a` unfolded (lines 236–238). -/
theorem source_partiel2425_S_def (M : ℕ → Ω → ℝ) (a : ℝ) (ω : Ω) :
    (∀ n : ℕ, partiel2425S M a ω ≤ n ↔ ∃ j ≤ n, a < M j ω ^ 2) ∧
    (partiel2425S M a ω = ⊤ ↔ ∀ n, M n ω ^ 2 ≤ a) := by
  constructor
  · intro n
    have h := hittingAfter_le_iff (u := fun n ω => M n ω ^ 2) (s := Set.Ioi a)
      (n := 0) (ω := ω) (i := n)
    simpa [partiel2425S] using h
  · rw [partiel2425S, hittingAfter_eq_top_iff]
    simp

theorem partiel2425_S_isStoppingTime (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : StronglyAdapted ℱ M) (a : ℝ) : IsStoppingTime ℱ (partiel2425S M a) := by
  have hA : Adapted ℱ (fun n ω => M n ω ^ 2) := fun n => ((hM n).measurable.pow_const 2)
  exact hA.isStoppingTime_hittingAfter measurableSet_Ioi

theorem partiel2425_before_S (M : ℕ → Ω → ℝ) (a : ℝ) (ω : Ω) (k : ℕ)
    (hk : (k : WithTop ℕ) < partiel2425S M a ω) : M k ω ^ 2 ≤ a := by
  have := notMem_of_lt_hittingAfter hk (Nat.zero_le k)
  simpa using this

/-- Pointwise algebra: if `y² ≤ a` then `|x²-y²| ≤ (x-y)² + 2|y||x-y| ≤ 2(x-y)² + a`. -/
theorem partiel2425_jump_alg (x y a : ℝ) (hy : y ^ 2 ≤ a) :
    |x ^ 2 - y ^ 2| ≤ (x - y) ^ 2 + 2 * |y| * |x - y| ∧
    (x - y) ^ 2 + 2 * |y| * |x - y| ≤ (x - y) ^ 2 + 2 * Real.sqrt a * |x - y| ∧
    |x ^ 2 - y ^ 2| ≤ 2 * (x - y) ^ 2 + a := by
  have hya : |y| ≤ Real.sqrt a := Real.abs_le_sqrt hy
  refine ⟨?_, ?_, ?_⟩
  · have : x ^ 2 - y ^ 2 = (x - y) ^ 2 + 2 * y * (x - y) := by ring
    rw [this]
    calc |(x - y) ^ 2 + 2 * y * (x - y)| ≤ |(x - y) ^ 2| + |2 * y * (x - y)| := abs_add_le _ _
      _ = (x - y) ^ 2 + 2 * |y| * |x - y| := by
        rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_two]
  · have := mul_le_mul_of_nonneg_right hya (abs_nonneg (x - y))
    nlinarith
  · rw [abs_le]
    constructor
    · nlinarith [sq_nonneg x, sq_nonneg (x - y)]
    · nlinarith [sq_nonneg (y - (x - y))]

/-- The indicator `|M²_{S_a}-M²_{S_a-1}| 1_{1 ≤ S_a < ∞}` as an extended function. -/
noncomputable def partiel2425JumpInd (M : ℕ → Ω → ℝ) (a : ℝ) (ω : Ω) : ℝ≥0∞ :=
  Set.indicator {ω | 1 ≤ partiel2425S M a ω ∧ partiel2425S M a ω < ⊤}
    (fun ω => ENNReal.ofReal (partiel2425Jump M (partiel2425S M a) ω)) ω

/-- The supremum of the squared increments `sup_{n≥1} (ΔM)_n²`. -/
noncomputable def partiel2425SupJump (M : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal ((M (n + 1) ω - M n ω) ^ 2)

theorem partiel2425_jumpInd_le (M : ℕ → Ω → ℝ) (a : ℝ) (ω : Ω) :
    partiel2425JumpInd M a ω ≤ 2 * partiel2425SupJump M ω + ENNReal.ofReal a := by
  unfold partiel2425JumpInd
  by_cases hω : 1 ≤ partiel2425S M a ω ∧ partiel2425S M a ω < ⊤
  · rw [Set.indicator_of_mem (show ω ∈ {ω | 1 ≤ partiel2425S M a ω ∧
      partiel2425S M a ω < ⊤} from hω)]
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : WithTop ℕ) = partiel2425S M a ω := by
      rcases partiel2425_withTop_cases (partiel2425S M a ω) with h | ⟨j, h⟩
      · exact absurd h hω.2.ne
      · exact ⟨j, h.symm⟩
    have hj1 : 1 ≤ j := by
      have := hω.1; rw [← hj] at this; exact_mod_cast this
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hm : (m : WithTop ℕ) < partiel2425S M a ω := by
      rw [← hj]; exact_mod_cast Nat.lt_succ_self m
    have hy := partiel2425_before_S M a ω m hm
    have halg := (partiel2425_jump_alg (M (m + 1) ω) (M m ω) a hy).2.2
    have hJ : partiel2425Jump M (partiel2425S M a) ω = |M (m + 1) ω ^ 2 - M m ω ^ 2| := by
      simp only [partiel2425Jump, ← hj, partiel2425_untopA_coe, Nat.add_sub_cancel]
    rw [hJ]
    calc ENNReal.ofReal |M (m + 1) ω ^ 2 - M m ω ^ 2|
        ≤ ENNReal.ofReal (2 * (M (m + 1) ω - M m ω) ^ 2 + a) := ENNReal.ofReal_le_ofReal halg
      _ ≤ ENNReal.ofReal (2 * (M (m + 1) ω - M m ω) ^ 2) + ENNReal.ofReal a :=
          ENNReal.ofReal_add_le
      _ = 2 * ENNReal.ofReal ((M (m + 1) ω - M m ω) ^ 2) + ENNReal.ofReal a := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ 2 * partiel2425SupJump M ω + ENNReal.ofReal a := by
          have hsup : ENNReal.ofReal ((M (m + 1) ω - M m ω) ^ 2) ≤ partiel2425SupJump M ω :=
            le_iSup (fun n => ENNReal.ofReal ((M (n + 1) ω - M n ω) ^ 2)) m
          gcongr
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | 1 ≤ partiel2425S M a ω ∧
      partiel2425S M a ω < ⊤} from hω)]
    exact zero_le

theorem partiel2425_measurable_supJump (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : StronglyAdapted ℱ M) : Measurable (partiel2425SupJump M) := by
  have h : ∀ n, Measurable (fun ω => ENNReal.ofReal ((M (n + 1) ω - M n ω) ^ 2)) := by
    intro n
    have h1 : Measurable (M (n + 1)) := ((hM (n + 1)).mono (ℱ.le _)).measurable
    have h2 : Measurable (M n) := ((hM n).mono (ℱ.le _)).measurable
    exact ENNReal.measurable_ofReal.comp ((h1.sub h2).pow_const 2)
  exact Measurable.iSup h

/-- **Question 2(a)** with its (corrected) solution (lines 240–241, 550–557): on
`{1 ≤ S_a < ∞}`, `|M_{S_a-1}| ≤ √a` and `|M²_{S_a}-M²_{S_a-1}| ≤ (ΔM)²_{S_a} +
2|M_{S_a-1}||(ΔM)_{S_a}| ≤ (ΔM)²_{S_a} + 2√a|(ΔM)_{S_a}|` (with the printed `b`
read as `a`) and `≤ 2 sup_n (ΔM)_n² + a`; hence
`E(|M²_{S_a}-M²_{S_a-1}| 1_{1≤S_a<∞}) ≤ 2C + a < ∞`. -/
theorem source_partiel2425_jump_integrable [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : StronglyAdapted ℱ M)
    (hC : (∫⁻ ω, ⨆ n, ENNReal.ofReal ((M (n + 1) ω - M n ω) ^ 2) ∂μ) < ∞)
    (a : ℝ) (ha : 0 < a) :
    (∀ ω (m : ℕ), partiel2425S M a ω = ((m + 1 : ℕ) : WithTop ℕ) →
      |M m ω| ≤ Real.sqrt a ∧
      |M (m + 1) ω ^ 2 - M m ω ^ 2| ≤
        (M (m + 1) ω - M m ω) ^ 2 + 2 * |M m ω| * |M (m + 1) ω - M m ω| ∧
      (M (m + 1) ω - M m ω) ^ 2 + 2 * |M m ω| * |M (m + 1) ω - M m ω| ≤
        (M (m + 1) ω - M m ω) ^ 2 + 2 * Real.sqrt a * |M (m + 1) ω - M m ω|) ∧
    (∀ ω, partiel2425JumpInd M a ω ≤
      2 * (⨆ n, ENNReal.ofReal ((M (n + 1) ω - M n ω) ^ 2)) + ENNReal.ofReal a) ∧
    (∫⁻ ω, partiel2425JumpInd M a ω ∂μ) ≤
      2 * (∫⁻ ω, ⨆ n, ENNReal.ofReal ((M (n + 1) ω - M n ω) ^ 2) ∂μ) +
        ENNReal.ofReal a ∧
    (∫⁻ ω, Set.indicator {ω | 1 ≤ partiel2425S M a ω ∧ partiel2425S M a ω < ⊤}
      (fun ω => ENNReal.ofReal |M (partiel2425S M a ω).untopA ω ^ 2 -
        M ((partiel2425S M a ω).untopA - 1) ω ^ 2|) ω ∂μ) < ∞ := by
  have _ := ha
  have hpt : ∀ ω (m : ℕ), partiel2425S M a ω = ((m + 1 : ℕ) : WithTop ℕ) →
      |M m ω| ≤ Real.sqrt a ∧
      |M (m + 1) ω ^ 2 - M m ω ^ 2| ≤
        (M (m + 1) ω - M m ω) ^ 2 + 2 * |M m ω| * |M (m + 1) ω - M m ω| ∧
      (M (m + 1) ω - M m ω) ^ 2 + 2 * |M m ω| * |M (m + 1) ω - M m ω| ≤
        (M (m + 1) ω - M m ω) ^ 2 + 2 * Real.sqrt a * |M (m + 1) ω - M m ω| := by
    intro ω m hm
    have hlt : (m : WithTop ℕ) < partiel2425S M a ω := by
      rw [hm]; exact_mod_cast Nat.lt_succ_self m
    have hy := partiel2425_before_S M a ω m hlt
    obtain ⟨h1, h2, -⟩ := partiel2425_jump_alg (M (m + 1) ω) (M m ω) a hy
    exact ⟨Real.abs_le_sqrt hy, h1, h2⟩
  have hle := partiel2425_jumpInd_le M a
  have hint : (∫⁻ ω, partiel2425JumpInd M a ω ∂μ) ≤
      2 * (∫⁻ ω, ⨆ n, ENNReal.ofReal ((M (n + 1) ω - M n ω) ^ 2) ∂μ) +
        ENNReal.ofReal a := by
    calc (∫⁻ ω, partiel2425JumpInd M a ω ∂μ)
        ≤ ∫⁻ ω, 2 * partiel2425SupJump M ω + ENNReal.ofReal a ∂μ := lintegral_mono hle
      _ = 2 * (∫⁻ ω, partiel2425SupJump M ω ∂μ) + ENNReal.ofReal a := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _
            (partiel2425_measurable_supJump ℱ M hM), lintegral_const, measure_univ, mul_one]
  refine ⟨hpt, hle, hint, ?_⟩
  exact lt_of_le_of_lt hint (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) hC,
    ENNReal.ofReal_lt_top⟩)

/-- Pointwise bound behind 2(b): `M²_{S_a∧n} ≤ a + M_0² 1_{S_a=0} +
|M²_{S_a}-M²_{S_a-1}| 1_{1≤S_a<∞}`. -/
theorem partiel2425_stopped_sq_le (M : ℕ → Ω → ℝ) (a : ℝ) (n : ℕ) (ω : Ω) :
    ENNReal.ofReal (stoppedProcess M (partiel2425S M a) n ω ^ 2) ≤
      ENNReal.ofReal a +
        Set.indicator {ω | partiel2425S M a ω = 0} (fun ω => ENNReal.ofReal (M 0 ω ^ 2)) ω +
        partiel2425JumpInd M a ω := by
  set S := partiel2425S M a with hSdef
  have hbefore : (n : WithTop ℕ) < S ω →
      ENNReal.ofReal (stoppedProcess M S n ω ^ 2) ≤ ENNReal.ofReal a := fun h => by
    rw [stoppedProcess_eq_of_le (u := M) (i := n) h.le]
    exact ENNReal.ofReal_le_ofReal (partiel2425_before_S M a ω n h)
  by_cases hlt : (n : WithTop ℕ) < S ω
  · exact (hbefore hlt).trans (le_add_right (le_add_right le_rfl))
  · push Not at hlt
    rcases partiel2425_withTop_cases (S ω) with htop | ⟨j, hj⟩
    · rw [htop] at hlt; exact absurd hlt (by simp)
    · rw [stoppedProcess_eq_of_ge (u := M) (i := n) hlt, hj, partiel2425_untopA_coe]
      cases j with
      | zero =>
          have hmem : ω ∈ {ω | S ω = 0} := by simp [hj]
          rw [Set.indicator_of_mem hmem]
          exact le_add_right (le_add_left le_rfl)
      | succ m =>
          have hmem : ω ∈ {ω | 1 ≤ S ω ∧ S ω < ⊤} := by
            refine ⟨?_, ?_⟩
            · rw [hj]; exact_mod_cast Nat.succ_pos m
            · rw [hj]; exact WithTop.coe_lt_top _
          have hJ : partiel2425JumpInd M a ω =
              ENNReal.ofReal |M (m + 1) ω ^ 2 - M m ω ^ 2| := by
            unfold partiel2425JumpInd
            rw [Set.indicator_of_mem hmem]
            simp only [partiel2425Jump, ← hSdef, hj, partiel2425_untopA_coe, Nat.add_sub_cancel]
          have hm : (m : WithTop ℕ) < S ω := by rw [hj]; exact_mod_cast Nat.lt_succ_self m
          have hy := partiel2425_before_S M a ω m hm
          rw [hJ]
          calc ENNReal.ofReal (M (m + 1) ω ^ 2)
              ≤ ENNReal.ofReal (a + |M (m + 1) ω ^ 2 - M m ω ^ 2|) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have := le_abs_self (M (m + 1) ω ^ 2 - M m ω ^ 2)
                linarith
            _ ≤ ENNReal.ofReal a + ENNReal.ofReal |M (m + 1) ω ^ 2 - M m ω ^ 2| :=
                ENNReal.ofReal_add_le
            _ ≤ _ := by gcongr; exact le_add_right le_rfl

/-- Corrected partition of `M_{S∧n}²` (by `{S > n}` and `{S ≤ n}`). -/
theorem partiel2425_stopped_sq_partition (M : ℕ → Ω → ℝ) (S : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    stoppedProcess M S n ω ^ 2 =
      Set.indicator {ω | (n : WithTop ℕ) < S ω} (fun ω => M n ω ^ 2) ω +
        Set.indicator {ω | S ω ≤ n} (fun ω => stoppedValue M S ω ^ 2) ω := by
  by_cases h : (n : WithTop ℕ) < S ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | (n : WithTop ℕ) < S ω} from h),
      Set.indicator_of_notMem (show ω ∉ {ω | S ω ≤ n} from fun h' => (not_le.2 h) h'),
      stoppedProcess_eq_of_le (u := M) (i := n) h.le, add_zero]
  · push Not at h
    rw [Set.indicator_of_notMem (show ω ∉ {ω | (n : WithTop ℕ) < S ω} from not_lt.2 h),
      Set.indicator_of_mem (show ω ∈ {ω | S ω ≤ n} from h),
      stoppedProcess_eq_of_ge (u := M) (i := n) h, zero_add]
    rfl

/-- **Question 2(b)** with its corrected solution (lines 242, 558–567): by Doob's
stopping theorem `E⟨M⟩_{S_a∧n} = E(M²_{S_a∧n}) - E(M_0²) ≤ E(M²_{S_a∧n})`,
`E(M²_{S_a∧n}) = E(M_n² 1_{S_a>n}) + E(M²_{S_a} 1_{S_a≤n})`, and
`E(M²_{S_a∧n}) ≤ a + E(M_0² 1_{S_a=0}) + E(|M²_{S_a}-M²_{S_a-1}| 1_{1≤S_a<∞}) < ∞`;
hence `sup_n E⟨M⟩_{S_a∧n} < ∞`. -/
theorem source_partiel2425_stopped_S_bracket_bounded [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ)
    (hC : (∫⁻ ω, ⨆ n, ENNReal.ofReal ((M (n + 1) ω - M n ω) ^ 2) ∂μ) < ∞)
    (a : ℝ) (ha : 0 < a) :
    (∀ n, ∫ ω, stoppedProcess (obliqueBracket ℱ μ M) (partiel2425S M a) n ω ∂μ =
      ∫ ω, stoppedProcess M (partiel2425S M a) n ω ^ 2 ∂μ - ∫ ω, M 0 ω ^ 2 ∂μ) ∧
    (∀ n, ∫ ω, stoppedProcess (obliqueBracket ℱ μ M) (partiel2425S M a) n ω ∂μ ≤
      ∫ ω, stoppedProcess M (partiel2425S M a) n ω ^ 2 ∂μ) ∧
    (∀ n, ∫ ω, stoppedProcess M (partiel2425S M a) n ω ^ 2 ∂μ =
      ∫ ω, Set.indicator {ω | (n : WithTop ℕ) < partiel2425S M a ω} (fun ω => M n ω ^ 2) ω ∂μ +
      ∫ ω, Set.indicator {ω | partiel2425S M a ω ≤ n}
        (fun ω => stoppedValue M (partiel2425S M a) ω ^ 2) ω ∂μ) ∧
    (∀ n, ∫⁻ ω, ENNReal.ofReal (stoppedProcess M (partiel2425S M a) n ω ^ 2) ∂μ ≤
      ENNReal.ofReal a +
        ∫⁻ ω, Set.indicator {ω | partiel2425S M a ω = 0}
          (fun ω => ENNReal.ofReal (M 0 ω ^ 2)) ω ∂μ +
        ∫⁻ ω, partiel2425JumpInd M a ω ∂μ) ∧
    ENNReal.ofReal a +
        ∫⁻ ω, Set.indicator {ω | partiel2425S M a ω = 0}
          (fun ω => ENNReal.ofReal (M 0 ω ^ 2)) ω ∂μ +
        ∫⁻ ω, partiel2425JumpInd M a ω ∂μ < ∞ ∧
    (⨆ n, ∫⁻ ω, ENNReal.ofReal
      (stoppedProcess (obliqueBracket ℱ μ M) (partiel2425S M a) n ω) ∂μ) < ∞ := by
  set S := partiel2425S M a with hSdef
  have hS : IsStoppingTime ℱ S := partiel2425_S_isStoppingTime ℱ M hM.stronglyAdapted a
  have hmom := wald_stopped_second_moment ℱ M hM hL2 hS
  have hL2S : ∀ n, MemLp (stoppedProcess M S n) 2 μ := memLp_stoppedProcess hS hL2
  have hAint : ∀ n, Integrable (stoppedProcess (obliqueBracket ℱ μ M) S n) μ :=
    integrable_stoppedProcess hS (partiel2425_integrable_bracket ℱ M)
  have h1 : ∀ n, ∫ ω, stoppedProcess (obliqueBracket ℱ μ M) S n ω ∂μ =
      ∫ ω, stoppedProcess M S n ω ^ 2 ∂μ - ∫ ω, M 0 ω ^ 2 ∂μ := fun n => by
    rw [hmom n]; ring
  have h2 : ∀ n, ∫ ω, stoppedProcess (obliqueBracket ℱ μ M) S n ω ∂μ ≤
      ∫ ω, stoppedProcess M S n ω ^ 2 ∂μ := fun n => by
    rw [h1 n]
    have : 0 ≤ ∫ ω, M 0 ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    linarith
  have hmeasLe : ∀ n : ℕ, MeasurableSet {ω | S ω ≤ n} := fun n =>
    ℱ.le n _ (hS.measurableSet_le n)
  have h3 : ∀ n, ∫ ω, stoppedProcess M S n ω ^ 2 ∂μ =
      ∫ ω, Set.indicator {ω | (n : WithTop ℕ) < S ω} (fun ω => M n ω ^ 2) ω ∂μ +
      ∫ ω, Set.indicator {ω | S ω ≤ n} (fun ω => stoppedValue M S ω ^ 2) ω ∂μ := by
    intro n
    have hset : {ω | (n : WithTop ℕ) < S ω} = {ω | S ω ≤ n}ᶜ := by
      ext ω; simp
    have hi1 : Integrable (Set.indicator {ω | (n : WithTop ℕ) < S ω}
        (fun ω => M n ω ^ 2)) μ := by
      rw [hset]; exact (hL2 n).integrable_sq.indicator (hmeasLe n).compl
    have hi2 : Integrable (Set.indicator {ω | S ω ≤ n}
        (fun ω => stoppedValue M S ω ^ 2)) μ := by
      have heq : Set.indicator {ω | S ω ≤ n} (fun ω => stoppedValue M S ω ^ 2) =
          Set.indicator {ω | S ω ≤ n} (fun ω => stoppedProcess M S n ω ^ 2) := by
        funext ω
        by_cases h : S ω ≤ n
        · rw [Set.indicator_of_mem (show ω ∈ {ω | S ω ≤ n} from h),
            Set.indicator_of_mem (show ω ∈ {ω | S ω ≤ n} from h),
            stoppedProcess_eq_of_ge (u := M) (i := n) h]
          rfl
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | S ω ≤ n} from h),
            Set.indicator_of_notMem (show ω ∉ {ω | S ω ≤ n} from h)]
      rw [heq]; exact (hL2S n).integrable_sq.indicator (hmeasLe n)
    rw [← integral_add hi1 hi2]
    exact integral_congr_ae (ae_of_all _ fun ω => partiel2425_stopped_sq_partition M S n ω)
  have hmeas0 : MeasurableSet {ω | S ω = 0} := by
    have := ℱ.le 0 _ (hS.measurableSet_eq 0)
    simpa using this
  have hM0meas : Measurable (fun ω => ENNReal.ofReal (M 0 ω ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((((hM.stronglyMeasurable 0).mono (ℱ.le 0)).measurable).pow_const 2)
  have hindmeas : Measurable (Set.indicator {ω | S ω = 0}
      (fun ω => ENNReal.ofReal (M 0 ω ^ 2))) := hM0meas.indicator hmeas0
  have h4 : ∀ n, ∫⁻ ω, ENNReal.ofReal (stoppedProcess M S n ω ^ 2) ∂μ ≤
      ENNReal.ofReal a +
        ∫⁻ ω, Set.indicator {ω | S ω = 0} (fun ω => ENNReal.ofReal (M 0 ω ^ 2)) ω ∂μ +
        ∫⁻ ω, partiel2425JumpInd M a ω ∂μ := by
    intro n
    calc ∫⁻ ω, ENNReal.ofReal (stoppedProcess M S n ω ^ 2) ∂μ
        ≤ ∫⁻ ω, (ENNReal.ofReal a +
            Set.indicator {ω | S ω = 0} (fun ω => ENNReal.ofReal (M 0 ω ^ 2)) ω +
            partiel2425JumpInd M a ω) ∂μ :=
          lintegral_mono fun ω => partiel2425_stopped_sq_le M a n ω
      _ = _ := by
          have hm1 : Measurable (fun ω => ENNReal.ofReal a +
              Set.indicator {ω | S ω = 0} (fun ω => ENNReal.ofReal (M 0 ω ^ 2)) ω) :=
            measurable_const.add hindmeas
          rw [lintegral_add_left hm1,
            lintegral_add_left (measurable_const (a := ENNReal.ofReal a)), lintegral_const,
            measure_univ, mul_one]
  have hJ := (source_partiel2425_jump_integrable ℱ M hM.stronglyAdapted hC a ha).2.2.1
  have h5 : ENNReal.ofReal a +
        ∫⁻ ω, Set.indicator {ω | S ω = 0} (fun ω => ENNReal.ofReal (M 0 ω ^ 2)) ω ∂μ +
        ∫⁻ ω, partiel2425JumpInd M a ω ∂μ < ∞ := by
    have hi : ∫⁻ ω, Set.indicator {ω | S ω = 0} (fun ω => ENNReal.ofReal (M 0 ω ^ 2)) ω ∂μ
        < ∞ := by
      refine lt_of_le_of_lt (lintegral_mono fun ω => Set.indicator_le_self _ _ ω) ?_
      exact (hL2 0).integrable_sq.lintegral_lt_top
    refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hi⟩, ?_⟩
    exact lt_of_le_of_lt hJ (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) hC,
      ENNReal.ofReal_lt_top⟩)
  have hnn : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ stoppedProcess (obliqueBracket ℱ μ M) S n ω := by
    filter_upwards [obliqueBracket_increasing_and_nonneg_ae (μ := μ) ℱ M] with ω hω n
    exact hω.2 _
  have h6 : (⨆ n, ∫⁻ ω, ENNReal.ofReal
      (stoppedProcess (obliqueBracket ℱ μ M) S n ω) ∂μ) < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun n => ?_) h5
    rw [← ofReal_integral_eq_lintegral_ofReal (hAint n)
      (by filter_upwards [hnn] with ω hω; exact hω n)]
    refine le_trans (ENNReal.ofReal_le_ofReal (h2 n)) ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hL2S n).integrable_sq
      (ae_of_all _ fun ω => sq_nonneg _)]
    exact h4 n
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Question 2(c)** with its solution (lines 243, 568): by monotone convergence,
`E⟨M⟩_{S_a} = sup_n E⟨M⟩_{S_a∧n} < ∞`, where a.s. `sup_n ⟨M⟩_{S_a∧n} = ⟨M⟩_{S_a}`
(`= ⟨M⟩_∞` on `{S_a = ∞}`). -/
theorem source_partiel2425_bracket_at_S_integrable [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ)
    (hC : (∫⁻ ω, ⨆ n, ENNReal.ofReal ((M (n + 1) ω - M n ω) ^ 2) ∂μ) < ∞)
    (a : ℝ) (ha : 0 < a) :
    (∀ᵐ ω ∂μ, (⨆ n, ENNReal.ofReal
        (stoppedProcess (obliqueBracket ℱ μ M) (partiel2425S M a) n ω)) =
      partiel2425BracketAt ℱ μ M (partiel2425S M a) ω) ∧
    (∫⁻ ω, ⨆ n, ENNReal.ofReal
        (stoppedProcess (obliqueBracket ℱ μ M) (partiel2425S M a) n ω) ∂μ) =
      ⨆ n, ∫⁻ ω, ENNReal.ofReal
        (stoppedProcess (obliqueBracket ℱ μ M) (partiel2425S M a) n ω) ∂μ ∧
    (∫⁻ ω, partiel2425BracketAt ℱ μ M (partiel2425S M a) ω ∂μ) < ∞ := by
  set S := partiel2425S M a with hSdef
  set A := obliqueBracket ℱ μ M with hA
  have hS : IsStoppingTime ℱ S := partiel2425_S_isStoppingTime ℱ M hM.stronglyAdapted a
  have hAad : StronglyAdapted ℱ A := partiel2425_bracket_stronglyMeasurable ℱ M
  have hmeas : ∀ n, Measurable (fun ω => ENNReal.ofReal (stoppedProcess A S n ω)) := fun n =>
    ENNReal.measurable_ofReal.comp
      (hAad.stronglyMeasurable_stoppedProcess_of_discrete hS n).measurable
  have hmono : ∀ᵐ ω ∂μ, Monotone (fun n => ENNReal.ofReal (stoppedProcess A S n ω)) := by
    filter_upwards [wald_stopped_bracket_monotone (μ := μ) ℱ M S] with ω hω
    exact fun i j hij => ENNReal.ofReal_le_ofReal (hω hij)
  have hmct := lintegral_iSup' (fun n => (hmeas n).aemeasurable) hmono
  have hbd := (source_partiel2425_stopped_S_bracket_bounded ℱ M hM hL2 hC a ha).2.2.2.2.2
  have hid : ∀ᵐ ω ∂μ, (⨆ n, ENNReal.ofReal (stoppedProcess A S n ω)) =
      partiel2425BracketAt ℱ μ M S ω := by
    filter_upwards [obliqueBracket_increasing_and_nonneg_ae (μ := μ) ℱ M] with ω hω
    obtain ⟨hmonoA, -⟩ := hω
    unfold partiel2425BracketAt
    rcases partiel2425_withTop_cases (S ω) with htop | ⟨j, hj⟩
    · simp only [htop, ↓reduceIte]
      rw [obliqueBracketInfinity]
      refine iSup_congr fun n => ?_
      rw [stoppedProcess_eq_of_le (u := A) (i := n) (by rw [htop]; exact le_top)]
    · have hne : S ω ≠ ⊤ := by rw [hj]; exact WithTop.coe_ne_top
      simp only [hne, ↓reduceIte]
      rw [hj, partiel2425_untopA_coe]
      refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal ?_) ?_
      · by_cases hn : (n : WithTop ℕ) ≤ S ω
        · rw [stoppedProcess_eq_of_le (u := A) (i := n) hn]
          rw [hj] at hn
          exact hmonoA (by exact_mod_cast hn)
        · push Not at hn
          rw [stoppedProcess_eq_of_ge (u := A) (i := n) hn.le, hj, partiel2425_untopA_coe]
      · refine le_trans (le_of_eq ?_) (le_iSup _ j)
        rw [stoppedProcess_eq_of_le (u := A) (i := j) (le_of_eq hj.symm)]
  refine ⟨hid, hmct, ?_⟩
  rw [← lintegral_congr_ae hid, hmct]
  exact hbd

/-- **Question 2(d)** with its solution (lines 244, 569–571): almost surely
`⟨M⟩_{S_a} < ∞`, in particular `⟨M⟩_∞ < ∞` on `{S_a = ∞}`. -/
theorem source_partiel2425_bracket_finite_on_S_top [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ)
    (hC : (∫⁻ ω, ⨆ n, ENNReal.ofReal ((M (n + 1) ω - M n ω) ^ 2) ∂μ) < ∞)
    (a : ℝ) (ha : 0 < a) :
    (∀ᵐ ω ∂μ, partiel2425BracketAt ℱ μ M (partiel2425S M a) ω < ⊤) ∧
    ∀ᵐ ω ∂μ, partiel2425S M a ω = ⊤ → obliqueBracketInfinity (μ := μ) ℱ M ω < ⊤ := by
  set S := partiel2425S M a with hSdef
  set A := obliqueBracket ℱ μ M with hA
  have hS : IsStoppingTime ℱ S := partiel2425_S_isStoppingTime ℱ M hM.stronglyAdapted a
  have hAad : StronglyAdapted ℱ A := partiel2425_bracket_stronglyMeasurable ℱ M
  obtain ⟨hid, hmct, hfin⟩ := source_partiel2425_bracket_at_S_integrable ℱ M hM hL2 hC a ha
  have hmeas : Measurable (fun ω => ⨆ n, ENNReal.ofReal (stoppedProcess A S n ω)) :=
    Measurable.iSup fun n => ENNReal.measurable_ofReal.comp
      (hAad.stronglyMeasurable_stoppedProcess_of_discrete hS n).measurable
  have hlt := ae_lt_top' hmeas.aemeasurable ((lintegral_congr_ae hid).trans_lt hfin).ne
  have h1 : ∀ᵐ ω ∂μ, partiel2425BracketAt ℱ μ M S ω < ⊤ := by
    filter_upwards [hlt, hid] with ω h h'
    rw [← h']; exact h
  refine ⟨h1, ?_⟩
  filter_upwards [h1] with ω h htop
  unfold partiel2425BracketAt at h
  simpa only [htop, ↓reduceIte] using h

/-- `⋃_{a≥1} {S_a = ∞} = {sup_n M_n² < ∞}` (pointwise), and `{M_n →}` is
contained in it. -/
theorem partiel2425_union_S_top (M : ℕ → Ω → ℝ) :
    (⋃ k : ℕ, {ω | partiel2425S M ((k : ℝ) + 1) ω = ⊤}) =
      {ω | (⨆ n, ENNReal.ofReal (M n ω ^ 2)) < ⊤} ∧
    {ω | ∃ l, Tendsto (fun n => M n ω) atTop (𝓝 l)} ⊆
      {ω | (⨆ n, ENNReal.ofReal (M n ω ^ 2)) < ⊤} := by
  constructor
  · ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      have hall := ((source_partiel2425_S_def M ((k : ℝ) + 1) ω).2).1 hk
      refine lt_of_le_of_lt (iSup_le fun n => ENNReal.ofReal_le_ofReal (hall n))
        ENNReal.ofReal_lt_top
    · intro h
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt h.ne
      refine ⟨k, ((source_partiel2425_S_def M _ ω).2).2 fun n => ?_⟩
      have h1 : ENNReal.ofReal (M n ω ^ 2) ≤ (k : ℝ≥0∞) :=
        (le_iSup (fun n => ENNReal.ofReal (M n ω ^ 2)) n).trans hk.le
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
      linarith
  · rintro ω ⟨l, hl⟩
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1
      (Metric.isBounded_range_of_tendsto _ hl)
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := C ^ 2))
    refine ENNReal.ofReal_le_ofReal ?_
    have := hC ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    have h0 : 0 ≤ |M n ω| := abs_nonneg _
    calc M n ω ^ 2 = |M n ω| ^ 2 := (sq_abs _).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ h0 this 2

/-- **Question 2(e)** with its solution (lines 245, 572–574): under
`E(sup_n (ΔM)_n²) < ∞`, `{⟨M⟩_∞ < ∞} = {M_n →}` almost surely: both inclusions hold
up to null sets, i.e. the two events are a.e. equal; the solution's set identities
`⋃_{a≥1}{S_a=∞} = {sup_n M_n² < ∞} ⊇ {M_n →}` hold pointwise. -/
theorem source_partiel2425_convergence_iff_finite_bracket [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ)
    (hC : (∫⁻ ω, ⨆ n, ENNReal.ofReal ((M (n + 1) ω - M n ω) ^ 2) ∂μ) < ∞) :
    (⋃ k : ℕ, {ω | partiel2425S M ((k : ℝ) + 1) ω = ⊤}) =
      {ω | (⨆ n, ENNReal.ofReal (M n ω ^ 2)) < ⊤} ∧
    {ω | ∃ l, Tendsto (fun n => M n ω) atTop (𝓝 l)} ⊆
      {ω | (⨆ n, ENNReal.ofReal (M n ω ^ 2)) < ⊤} ∧
    μ ({ω | obliqueBracketInfinity (μ := μ) ℱ M ω < ⊤} ∩
      {ω | ∃ l, Tendsto (fun n => M n ω) atTop (𝓝 l)}ᶜ) = 0 ∧
    μ ({ω | ∃ l, Tendsto (fun n => M n ω) atTop (𝓝 l)} ∩
      {ω | obliqueBracketInfinity (μ := μ) ℱ M ω < ⊤}ᶜ) = 0 ∧
    ({ω | obliqueBracketInfinity (μ := μ) ℱ M ω < ⊤} : Set Ω) =ᵐ[μ]
      {ω | ∃ l, Tendsto (fun n => M n ω) atTop (𝓝 l)} := by
  obtain ⟨hU, hsub⟩ := partiel2425_union_S_top M
  have h1 := (source_partiel2425_finite_bracket_converges ℱ M hM hL2).2.2.2
  have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ, partiel2425S M ((k : ℝ) + 1) ω = ⊤ →
      obliqueBracketInfinity (μ := μ) ℱ M ω < ⊤ :=
    ae_all_iff.2 fun k =>
      (source_partiel2425_bracket_finite_on_S_top ℱ M hM hL2 hC ((k : ℝ) + 1)
        (by positivity)).2
  have h2 : μ ({ω | ∃ l, Tendsto (fun n => M n ω) atTop (𝓝 l)} ∩
      {ω | obliqueBracketInfinity (μ := μ) ℱ M ω < ⊤}ᶜ) = 0 := by
    rw [← ae_iff.mp (show ∀ᵐ ω ∂μ, ω ∉ ({ω | ∃ l, Tendsto (fun n => M n ω) atTop (𝓝 l)} ∩
        {ω | obliqueBracketInfinity (μ := μ) ℱ M ω < ⊤}ᶜ) from ?_)]
    · congr 1; ext ω; simp
    filter_upwards [hall] with ω hω
    rintro ⟨hconv, hnot⟩
    have hb := hsub hconv
    rw [← hU] at hb
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hb
    exact hnot (hω k hk)
  refine ⟨hU, hsub, h1, h2, ?_⟩
  rw [ae_eq_set, Set.sdiff_eq, Set.sdiff_eq]
  exact ⟨h1, h2⟩

/-! ### Counterexample to two printed steps of the solution of question 2 -/

/-- Two-point probability on `Bool`: `true` with probability `1/10`. -/
noncomputable def partiel2425Coin : Measure Bool :=
  (1 / 10 : ℝ≥0∞) • Measure.dirac true + (9 / 10 : ℝ≥0∞) • Measure.dirac false

instance partiel2425Coin_isProbability : IsProbabilityMeasure partiel2425Coin := by
  constructor
  simp only [partiel2425Coin, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.add_div]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

theorem partiel2425_coin_integral (f : Bool → ℝ) :
    ∫ b, f b ∂partiel2425Coin = f true / 10 + 9 * f false / 10 := by
  rw [partiel2425Coin, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  · simp only [smul_eq_mul]
    rw [ENNReal.toReal_div, ENNReal.toReal_div]
    norm_num
    ring
  · exact (integrable_dirac (by simp)).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))
  · exact (integrable_dirac (by simp)).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))

/-- Filtration `ℱ_0 = {∅, Ω}`, `ℱ_n = 𝒫(Bool)` for `n ≥ 1`. -/
def partiel2425CexFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else ⊤
  mono' i j hij := by
    show (if i = 0 then ⊥ else ⊤) ≤ (if j = 0 then ⊥ else ⊤)
    split_ifs with hi hj
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  le' i := by
    show (if i = 0 then ⊥ else ⊤) ≤ _
    split_ifs
    · exact bot_le
    · exact le_rfl

/-- `M_0 = 0`, `M_n = 9` on `true` and `-1` on `false` for `n ≥ 1`. -/
noncomputable def partiel2425CexM (n : ℕ) (b : Bool) : ℝ :=
  if n = 0 then 0 else if b then 9 else -1

theorem partiel2425_cex_martingale :
    Martingale partiel2425CexM partiel2425CexFiltration partiel2425Coin := by
  have h0 : partiel2425CexFiltration 0 = ⊥ := by
    simp [partiel2425CexFiltration]
  have hs : ∀ n, partiel2425CexFiltration (n + 1) = (inferInstance : MeasurableSpace Bool) := by
    intro n; simp [partiel2425CexFiltration]; rfl
  refine martingale_of_condExp_sub_eq_zero_nat ?_ (fun n => Integrable.of_finite) ?_
  · intro n
    cases n with
    | zero =>
        have : partiel2425CexM 0 = fun _ => 0 := by funext b; simp [partiel2425CexM]
        rw [this]; exact stronglyMeasurable_const
    | succ n => rw [hs n]; exact StronglyMeasurable.of_discrete
  · intro n
    cases n with
    | zero =>
        rw [h0, condExp_bot']
        refine ae_of_all _ fun b => ?_
        simp only [Pi.zero_apply, smul_eq_mul]
        rw [partiel2425_coin_integral]
        norm_num [partiel2425CexM]
    | succ n =>
        have : partiel2425CexM (n + 1 + 1) - partiel2425CexM (n + 1) = 0 := by
          funext b; simp [partiel2425CexM]
        rw [this, condExp_zero]

theorem partiel2425_cex_S_true : partiel2425S partiel2425CexM 1 true = 1 := by
  have hdef := source_partiel2425_S_def partiel2425CexM 1 true
  have hle : partiel2425S partiel2425CexM 1 true ≤ ((1 : ℕ) : WithTop ℕ) :=
    (hdef.1 1).2 ⟨1, le_rfl, by norm_num [partiel2425CexM]⟩
  have hnot : ¬ partiel2425S partiel2425CexM 1 true ≤ ((0 : ℕ) : WithTop ℕ) := by
    rw [hdef.1 0]
    rintro ⟨j, hj, h⟩
    obtain rfl : j = 0 := by omega
    norm_num [partiel2425CexM] at h
  rcases partiel2425_withTop_cases (partiel2425S partiel2425CexM 1 true) with h | ⟨j, h⟩
  · rw [h] at hle; exact absurd hle (by simp)
  · rw [h] at hle hnot ⊢
    have h1 : j ≤ 1 := by exact_mod_cast hle
    have h2 : ¬ j ≤ 0 := fun h' => hnot (by exact_mod_cast h')
    obtain rfl : j = 1 := by omega
    rfl

theorem partiel2425_cex_S_false : partiel2425S partiel2425CexM 1 false = ⊤ := by
  refine ((source_partiel2425_S_def partiel2425CexM 1 false).2).2 fun n => ?_
  cases n <;> norm_num [partiel2425CexM]

/-- **False literals, solution of question 2** (lines 552–557 and 561–567). On the
two-point square-integrable martingale `M_0 = 0`, `M_n = ξ` (`n ≥ 1`) with
`P(ξ = 9) = 1/10`, `P(ξ = -1) = 9/10`, one has `C = E(sup (ΔM)²) = 9 < ∞` and,
for `a = 1`, `S_1 = 1` on `{ξ = 9}` and `S_1 = ∞` on `{ξ = -1}`. Then
(i) the printed pointwise bound `|M²_{S_a}-M²_{S_a-1}| ≤ C + 2√a + √C` on
`{1 ≤ S_a < ∞}` (the undefined `b` read as `a`) fails with probability `1/10`
(`81 > 14`); (ii) the printed partition
`E(M²_{S_a∧n}) = E(M_n² 1_{S_a=∞}) + E(M²_{S_a} 1_{S_a<∞})` fails at `n = 0`
(`0 ≠ 81/10`). Corrected versions: `source_partiel2425_jump_integrable` (bound
in expectation) and `source_partiel2425_stopped_S_bracket_bounded` (partition by
`{S_a > n}`, `{S_a ≤ n}`). -/
theorem source_partiel2425_solution2_printed_counterexample :
    let μ := partiel2425Coin
    let ℱ := partiel2425CexFiltration
    let M := partiel2425CexM
    let S := partiel2425S M 1
    let C := ∫⁻ ω, ⨆ n, ENNReal.ofReal ((M (n + 1) ω - M n ω) ^ 2) ∂μ
    Martingale M ℱ μ ∧ (∀ n, MemLp (M n) 2 μ) ∧ C < ∞ ∧ C.toReal = 9 ∧
      S true = 1 ∧ S false = ⊤ ∧
      0 < μ {ω | 1 ≤ S ω ∧ S ω < ⊤ ∧
        C.toReal + 2 * Real.sqrt 1 + Real.sqrt C.toReal < partiel2425Jump M S ω} ∧
      ∫ ω, stoppedProcess M S 0 ω ^ 2 ∂μ = 0 ∧
      ∫ ω, Set.indicator {ω | S ω = ⊤} (fun ω => M 0 ω ^ 2) ω ∂μ +
        ∫ ω, Set.indicator {ω | S ω < ⊤} (fun ω => stoppedValue M S ω ^ 2) ω ∂μ = 81 / 10 := by
  intro μ ℱ M S C
  have hT : S true = 1 := partiel2425_cex_S_true
  have hF : S false = ⊤ := partiel2425_cex_S_false
  have hsup : ∀ b, (⨆ n, ENNReal.ofReal ((M (n + 1) b - M n b) ^ 2)) =
      ENNReal.ofReal ((M 1 b - M 0 b) ^ 2) := by
    intro b
    refine le_antisymm (iSup_le fun n => ?_) (le_iSup (fun n =>
      ENNReal.ofReal ((M (n + 1) b - M n b) ^ 2)) 0)
    cases n with
    | zero => exact le_rfl
    | succ n => simp [M, partiel2425CexM]
  have hC : C = (1 / 10 : ℝ≥0∞) * ENNReal.ofReal 81 + (9 / 10 : ℝ≥0∞) * ENNReal.ofReal 1 := by
    simp only [C, hsup]
    rw [show μ = partiel2425Coin from rfl, partiel2425Coin, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    norm_num [M, partiel2425CexM]
  have hCtop : C < ∞ := by
    rw [hC]
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (ENNReal.div_lt_top (by norm_num) (by norm_num)) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top (ENNReal.div_lt_top (by norm_num) (by norm_num)) ENNReal.ofReal_lt_top⟩
  have hC9 : C.toReal = 9 := by
    rw [hC, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_div, ENNReal.toReal_div]
    norm_num
  have hmem : true ∈ {ω | 1 ≤ S ω ∧ S ω < ⊤ ∧
      C.toReal + 2 * Real.sqrt 1 + Real.sqrt C.toReal < partiel2425Jump M S ω} := by
    refine ⟨by rw [hT], by rw [hT]; exact WithTop.coe_lt_top _, ?_⟩
    rw [hC9]
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [partiel2425Jump, hT, Real.sqrt_one, h9]
    rw [show ((1 : WithTop ℕ)).untopA = 1 from rfl]
    norm_num [M, partiel2425CexM]
  have hpos : 0 < μ {true} := by
    simp only [μ, partiel2425Coin, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton true)]
    simp
  refine ⟨partiel2425_cex_martingale, fun n => ?_, hCtop, hC9, hT, hF,
    lt_of_lt_of_le hpos (measure_mono (Set.singleton_subset_iff.2 hmem)), ?_, ?_⟩
  · refine MemLp.of_bound (StronglyMeasurable.of_discrete).aestronglyMeasurable 9 ?_
    refine ae_of_all _ fun b => ?_
    simp only [M, partiel2425CexM, Real.norm_eq_abs]
    split_ifs <;> norm_num
  · have : ∀ ω, stoppedProcess M S 0 ω = 0 := fun ω => by
      rw [stoppedProcess_eq_of_le (u := M) (i := 0) bot_le]; simp [M, partiel2425CexM]
    simp [this]
  · rw [partiel2425_coin_integral, partiel2425_coin_integral]
    simp only [Set.indicator, Set.mem_ofPred_eq, hT, hF, stoppedValue]
    norm_num [M, partiel2425CexM]

end ProSto.Martingales
