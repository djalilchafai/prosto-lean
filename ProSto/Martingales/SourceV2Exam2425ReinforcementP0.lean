import ProSto.Martingales.SourceExam2425ReinforcementGeometric

/-!
# Examen 2024–2025, geometric reinforcement, question 3(g) with `p_0 := p_1` (corrected source v2)

Source: `examen-prosto-2024-2025.tex` (corrected source v2), solution of part 3:

* lines 806–807: « pour `d = 0`, le premier pas est forcé (`|Δ_{N+1}| = 1`), donc cette
  probabilité vaut `p_1` : nous posons `p_0 := p_1` »;
* lines 812–817: `ℙ(∃ N ≥ 0, ∀ n ≥ N, |Δ_{n+1}| = |Δ_n|+1) ≥ sup_N ℙ(∀ n ≥ N, …)
  = sup_N ∑_{d=0}^∞ p_d ℙ(|Δ_N| = d)`;
* lines 821–825: for every `D ≥ 0`,
  `sup_N ∑_{d=0}^∞ p_d ℙ(|Δ_N|=d) ≥ sup_N ∑_{d=D}^∞ p_d ℙ(|Δ_N|=d) ≥ p_D`,
  and (lines 826–828) since `p_D → 1`, a.s. `|Δ|` is increasing from some rank on.

In v2 the symbol `p_0` means `p_1` (not `∏_{k ≥ 0} 1/(1+ρ^{-k}) = p_1/2`, which is what
`reinfP ρ 0` and `reinfSolSum` of `SourceExam2425ReinforcementGeometric` use). This module
introduces `reinfPV2 ρ d = p_d` with the v2 convention and proves the displays of lines
812–817 and 821–825 for it, on the same model and hypotheses as
`source_exam2425_reinforcement_geometric_solution_sup` / `…_solution_tail_bound`
(`U : ℕ → Ω → I` measurable, `(U_{n+1})_n` independent uniform, `ρ > 1`, any initial colour
`x0`). The equality `ℙ(E_N) = ∑_{d ≥ 0} p_d ℙ(|Δ_N| = d)` even holds for every `N` (total
probability), which is the natural reading of the `=` of line 816.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology unitInterval

noncomputable section

namespace ProSto.Martingales

/-- p_0 := p_1, corrected source v2, l.806-807: `reinfPV2 ρ d = p_d = ∏_{k=d}^∞ 1/(1+ρ^{-k})`
for `d ≥ 1`, and `reinfPV2 ρ 0 = p_1`. -/
def reinfPV2 (ρ : ℝ) (d : ℕ) : ℝ := if d = 0 then reinfP ρ 1 else reinfP ρ d

theorem reinfPV2_mono {ρ : ℝ} (hρ : 1 < ρ) {a b : ℕ} (hab : a ≤ b) : reinfPV2 ρ a ≤ reinfPV2 ρ b := by
  unfold reinfPV2
  split_ifs with ha hb hb
  · exact le_rfl
  · exact reinfP_mono hρ (by omega)
  · omega
  · exact reinfP_mono hρ hab

theorem reinfPV2_mem {ρ : ℝ} (hρ : 1 < ρ) (d : ℕ) : reinfPV2 ρ d ∈ Icc (0 : ℝ) 1 := by
  unfold reinfPV2; split_ifs
  · exact reinfP_mem hρ 1
  · exact reinfP_mem hρ d

theorem reinfPV2_tendsto_one {ρ : ℝ} (hρ : 1 < ρ) : Tendsto (reinfPV2 ρ) atTop (𝓝 1) := by
  refine (reinfP_tendsto_one hρ).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  unfold reinfPV2; simp only [show d ≠ 0 by omega, ite_false]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

section Conditional

variable (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → I) (hU : ∀ n, Measurable (U n))
  (hind : iIndepFun (fun n => U (n + 1)) P) (hlaw : ∀ n, HasLaw (U (n + 1)) volume P)
  {ρ : ℝ} (hρ : 1 < ρ) (x0 : Bool)

/-- Shorthand for the imbalance of the geometric model (same as in
`SourceExam2425ReinforcementGeometric`). -/
local notation "Δ[" n ", " ω "]" => reinfΔ (reinfPath (reinfGeo ρ) x0 (fun k => U k ω)) n

include hU hind hlaw hρ in
/-- `ℙ(|Δ_N| = d, ∀ n ≥ N, |Δ_{n+1}| = |Δ_n|+1) = p_d ℙ(|Δ_N| = d)` for every `d ≥ 0`, with
`p_0 := p_1` (for `d ≥ 1` this is `run_conditional`; for `d = 0` the first step is forced). -/
theorem reinf_v2_level_run (N d : ℕ) :
    P.real ({ω | Δ[N, ω].natAbs = d} ∩ {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}) =
      reinfPV2 ρ d * P.real {ω | Δ[N, ω].natAbs = d} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [reinfPV2, ↓reduceIte]; rw [mul_comm]
    have hB := reinf_geometric_natAbs_eq_measurable (ρ := ρ) U hU x0 N 0
    have hB' : MeasurableSet[reinfFiltration U hU (N + 1)] {ω | Δ[N, ω].natAbs = 0} :=
      (reinfFiltration U hU).mono (Nat.le_succ N) _ hB
    have hset : {ω | Δ[N, ω].natAbs = 0} ∩ {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} =
        {ω | Δ[N, ω].natAbs = 0} ∩ {ω | ∀ n ≥ N + 1, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h0, h⟩; exact ⟨h0, fun n hn => h n (by omega)⟩
      · rintro ⟨h0, h⟩
        refine ⟨h0, fun n hn => ?_⟩
        by_cases hnN : n = N
        · rw [hnN]
          have := reinf_geometric_step_zero U hρ x0 N {ω | Δ[N, ω].natAbs = 0}
            (fun ω hω => Int.natAbs_eq_zero.mp hω)
          have hmem : ω ∈ {ω | Δ[N, ω].natAbs = 0} ∩ {ω | |Δ[N + 1, ω]| = |Δ[N, ω]| + 1} := by
            rw [this]; exact h0
          exact hmem.2
        · exact h n (by omega)
    rw [hset]
    refine reinfRun_limit_eq P U hU hind hlaw hρ x0 (N + 1) 1 le_rfl _ hB' fun ω hω => ?_
    have h0 : Δ[N, ω] = 0 := Int.natAbs_eq_zero.mp hω
    rw [reinf_geometric_Δ_succ hρ, h0]; split_ifs <;> rfl
  · simp only [reinfPV2, show d ≠ 0 by omega, ↓reduceIte]; rw [mul_comm]
    exact ((source_exam2425_reinforcement_geometric_run_conditional P U hU hind hlaw hρ x0).1
      N d hd).1

omit [IsProbabilityMeasure P] in
/-- The series in `d` only have the finitely many terms `d ≤ N` (since `|Δ_N| ≤ N`). -/
theorem reinf_v2_hasSum (N : ℕ) (F : ℕ → ℝ → ℝ) (hF : ∀ d, F d 0 = 0) :
    HasSum (fun d => F d (P.real {ω | Δ[N, ω].natAbs = d}))
      (∑ d ∈ Finset.range (N + 1), F d (P.real {ω | Δ[N, ω].natAbs = d})) := by
  refine hasSum_sum_of_ne_finset_zero fun d hd => ?_
  have : N < d := by simpa using hd
  rw [reinf_geometric_level_null (ρ := ρ) U x0 N d this]; simp [hF]

include hU hind hlaw hρ in
/-- **Corrected source v2**, `examen-prosto-2024-2025.tex` v2 lines 806–807, 812–817, 821–825
(solution of question 3(g)), with `p_d = reinfPV2 ρ d` (`p_0 := p_1`, l. 806–807),
`E_N = {∀ n ≥ N, |Δ_{n+1}| = |Δ_n|+1}`:

(a) for every `N`, `∑_{d ≥ 0} p_d ℙ(|Δ_N| = d)` is summable and equals `ℙ(E_N)` (total
probability);
(b) `ℙ(∃ N, ∀ n ≥ N, …) ≥ sup_N ℙ(E_N) = sup_N ∑_{d ≥ 0} p_d ℙ(|Δ_N| = d)` (bounded real
suprema over `N ∈ ℕ`);
(c) for every `D ≥ 0` (`D = 0` included), the tails `∑_{d ≥ D}` are summable, bounded in `N`, and
`sup_N ∑_{d≥0} p_d ℙ(|Δ_N|=d) ≥ sup_N ∑_{d≥D} p_d ℙ(|Δ_N|=d) ≥ p_D`; since `p_D → 1`, the
supremum is `1`, `ℙ(∃ N, ∀ n ≥ N, …) = 1`, and a.s. `|Δ|` is increasing from some rank on. -/
theorem source_v2_exam2425_reinforcement_p0_solution_sup :
    -- (a) l. 816: total probability, for every `N`
    (∀ N, Summable (fun d => reinfPV2 ρ d * P.real {ω | Δ[N, ω].natAbs = d}) ∧
      P.real {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} =
        ∑' d, reinfPV2 ρ d * P.real {ω | Δ[N, ω].natAbs = d}) ∧
    -- (b) l. 812–817
    BddAbove (range fun N => P.real {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}) ∧
    BddAbove (range fun N => ∑' d, reinfPV2 ρ d * P.real {ω | Δ[N, ω].natAbs = d}) ∧
    (⨆ N, P.real {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}) ≤
      P.real {ω | ∃ N, ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} ∧
    (⨆ N, P.real {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}) =
      ⨆ N, ∑' d, reinfPV2 ρ d * P.real {ω | Δ[N, ω].natAbs = d} ∧
    -- (c) l. 821–825, every `D ≥ 0`
    (∀ D N, Summable (fun d => if D ≤ d then reinfPV2 ρ d * P.real {ω | Δ[N, ω].natAbs = d} else 0)) ∧
    (∀ D, BddAbove (range fun N =>
      ∑' d, if D ≤ d then reinfPV2 ρ d * P.real {ω | Δ[N, ω].natAbs = d} else 0)) ∧
    (∀ D, (⨆ N, ∑' d, if D ≤ d then reinfPV2 ρ d * P.real {ω | Δ[N, ω].natAbs = d} else 0) ≤
        ⨆ N, ∑' d, reinfPV2 ρ d * P.real {ω | Δ[N, ω].natAbs = d} ∧
      reinfPV2 ρ D ≤
        ⨆ N, ∑' d, if D ≤ d then reinfPV2 ρ d * P.real {ω | Δ[N, ω].natAbs = d} else 0) ∧
    -- l. 826–828: conclusion
    Tendsto (reinfPV2 ρ) atTop (𝓝 1) ∧
    (⨆ N, ∑' d, reinfPV2 ρ d * P.real {ω | Δ[N, ω].natAbs = d}) = 1 ∧
    P.real {ω | ∃ N, ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} = 1 ∧
    ∀ᵐ ω ∂P, ∃ N, ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1 := by
  -- notation for the proof
  set E : ℕ → Set Ω := fun N => {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} with hEdef
  set B : ℕ → ℕ → Set Ω := fun N d => {ω | Δ[N, ω].natAbs = d} with hBdef
  set S : ℕ → ℕ → ℝ := fun D N =>
    ∑' d, if D ≤ d then reinfPV2 ρ d * P.real (B N d) else 0 with hSdef
  set T : ℕ → ℝ := fun N => ∑' d, reinfPV2 ρ d * P.real (B N d) with hTdef
  have hBm (N d : ℕ) : MeasurableSet (B N d) :=
    (reinfFiltration U hU).le N _ (reinf_geometric_natAbs_eq_measurable (ρ := ρ) U hU x0 N d)
  -- finite forms
  have hT_has (N : ℕ) : HasSum (fun d => reinfPV2 ρ d * P.real (B N d))
      (∑ d ∈ Finset.range (N + 1), reinfPV2 ρ d * P.real (B N d)) :=
    reinf_v2_hasSum P U x0 (ρ := ρ) N (fun d p => reinfPV2 ρ d * p) (fun d => mul_zero _)
  have hS_has (D N : ℕ) : HasSum (fun d => if D ≤ d then reinfPV2 ρ d * P.real (B N d) else 0)
      (∑ d ∈ Finset.range (N + 1), if D ≤ d then reinfPV2 ρ d * P.real (B N d) else 0) :=
    reinf_v2_hasSum P U x0 (ρ := ρ) N
      (fun d p => if D ≤ d then reinfPV2 ρ d * p else 0) (fun d => by simp)
  -- (a) total probability
  have hEN (N : ℕ) : P.real (E N) = T N := by
    show P.real (E N) = ∑' d, reinfPV2 ρ d * P.real (B N d)
    rw [(hT_has N).tsum_eq]
    have hcover : E N = ⋃ d ∈ Finset.range (N + 1), (B N d ∩ E N) := by
      ext ω
      simp only [mem_iUnion, Finset.mem_range, exists_prop, mem_inter_iff]
      have := reinfΔ_natAbs_le (reinfPath (reinfGeo ρ) x0 (fun k => U k ω)) N
      constructor
      · intro h; exact ⟨_, by omega, rfl, h⟩
      · rintro ⟨d, -, -, h⟩; exact h
    rw [hcover, measureReal_biUnion_finset (f := fun d => B N d ∩ E N)
      (fun i _ j _ hij => Set.disjoint_left.mpr
      fun ω h1 h2 => hij (h1.1.symm.trans h2.1))
      (fun d _ => (hBm N d).inter (reinf_geometric_run_event_measurable (ρ := ρ) U hU x0 N))
      (fun _ _ => measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun d _ => reinf_v2_level_run P U hU hind hlaw hρ x0 N d
  have hTS0 (N : ℕ) : S 0 N = T N := by simp only [hSdef, hTdef, zero_le, ite_true]
  -- bounds
  have hT1 (N : ℕ) : T N ≤ 1 := hEN N ▸ measureReal_le_one
  have hSle (D N : ℕ) : S D N ≤ T N := by
    rw [hSdef, hTdef]; dsimp only
    rw [(hS_has D N).tsum_eq, (hT_has N).tsum_eq]
    refine Finset.sum_le_sum fun d _ => ?_
    have := mul_nonneg (reinfPV2_mem hρ d).1 (measureReal_nonneg (μ := P) (s := B N d))
    split_ifs <;> simp_all
  have hSlow (D N : ℕ) : reinfPV2 ρ D * P.real {ω | D ≤ Δ[N, ω].natAbs} ≤ S D N := by
    rw [hSdef]; dsimp only
    rw [(hS_has D N).tsum_eq, ← reinf_geometric_level_sum P U hU x0 N D, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right (reinfPV2_mono hρ h) measureReal_nonneg
    · simp
  have hbE : BddAbove (range fun N => P.real (E N)) := ⟨1, fun _ ⟨N, hN⟩ => hN ▸ measureReal_le_one⟩
  have hbT : BddAbove (range T) := ⟨1, fun _ ⟨N, hN⟩ => hN ▸ hT1 N⟩
  have hbS (D : ℕ) : BddAbove (range (S D)) :=
    ⟨1, fun _ ⟨N, hN⟩ => hN ▸ (hSle D N).trans (hT1 N)⟩
  have hET : (fun N => P.real (E N)) = T := funext hEN
  -- (c)
  have hc (D : ℕ) : (⨆ N, S D N) ≤ ⨆ N, T N ∧ reinfPV2 ρ D ≤ ⨆ N, S D N := by
    refine ⟨ciSup_le fun N => (hSle D N).trans (le_ciSup hbT N), ?_⟩
    have := (reinf_geometric_tail_prob P U hU hind hlaw hρ x0 D).const_mul (reinfPV2 ρ D)
    rw [mul_one] at this
    exact le_of_tendsto' this fun N => (hSlow D N).trans (le_ciSup (hbS D) N)
  have hT1' : (⨆ N, T N) = 1 := by
    refine le_antisymm (ciSup_le hT1) ?_
    exact le_of_tendsto' (reinfPV2_tendsto_one hρ) fun D => (hc D).2.trans (hc D).1
  -- (b)
  have hEx_ge : (⨆ N, P.real (E N)) ≤ P.real {ω | ∃ N, ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} :=
    ciSup_le fun N => measureReal_mono fun ω hω => ⟨N, hω⟩
  have hEx1 : P.real {ω | ∃ N, ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} = 1 := by
    refine le_antisymm measureReal_le_one ?_
    rw [← hT1', ← hET]; exact hEx_ge
  refine ⟨fun N => ⟨(hT_has N).summable, hEN N⟩, hbE, hbT, hEx_ge, by rw [hET], fun D N =>
    (hS_has D N).summable, hbS, hc, reinfPV2_tendsto_one hρ, hT1', hEx1, ?_⟩
  filter_upwards [source_exam2425_reinforcement_geometric_eventually_increasing P U hU hind hlaw hρ x0]
    with ω hω
  obtain ⟨N, hN, -⟩ := hω
  exact ⟨N, hN⟩

end Conditional

end ProSto.Martingales
