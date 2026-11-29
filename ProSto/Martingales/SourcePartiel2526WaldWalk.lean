import ProSto.Martingales.SourcePartiel2526Wald
import ProSto.Martingales.SourceGamblerRuinFairDuration
import ProSto.Martingales.SourceGamblerRuinExitTime
import ProSto.Martingales.SourceGamblerRuinWalk
import Mathlib.Probability.Independence.InfinitePi

/-!
# Partiel 2025/2026, exercise 3, question 5: `M_T ∈ L²` with `⟨M⟩_T ∉ L¹`

Source: `partiel-prosto-2025-2026.tex`, statement lines 215–216 and solution
lines 588–593.

The simple symmetric random walk `M_0 = 0`, `M_n = Z_1 + ⋯ + Z_n` (here
`Z` is indexed from `0`: `M_n = ∑_{k<n} Z_k`) with i.i.d. fair `±1` steps, on
any probability space, and `T = inf{n ≥ 1 : M_n = 0}`. The almost sure
finiteness of `T` is derived from the fair gambler's ruin probabilities (the
walk that never returns to `0` stays on one side, so it leaves `(-1, b)` at
`b`, or `(-b, 1)` at `-b`, events of probability `1/(b+1)`); `E(T) = ∞` then
follows from Wald's second formula (question 4): otherwise
`0 = E(M_T²) = E(⟨M⟩_T) = E(T) ≥ 1`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
namespace ProSto.Martingales

/-! ## Deterministic facts on `±1` paths -/

theorem partiel2526_path_int (x : ℕ → ℝ) (hx0 : x 0 = 0)
    (hinc : ∀ n, x (n + 1) - x n = 1 ∨ x (n + 1) - x n = -1) : ∀ n, ∃ z : ℤ, x n = z := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp [hx0]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    rcases hinc n with h | h
    · exact ⟨z + 1, by push_cast; linarith⟩
    · exact ⟨z - 1, by push_cast; linarith⟩

/-- A `±1` path from `0` with `x_1 = 1` which never returns to `0` stays `≥ 1`. -/
theorem partiel2526_path_positive (x : ℕ → ℝ) (hx0 : x 0 = 0)
    (hinc : ∀ n, x (n + 1) - x n = 1 ∨ x (n + 1) - x n = -1) (h1 : x 1 = 1)
    (hne : ∀ n, 1 ≤ n → x n ≠ 0) : ∀ n, 1 ≤ n → 1 ≤ x n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [h1]
  | succ n hn ih =>
    obtain ⟨z, hz⟩ := partiel2526_path_int x hx0 hinc (n + 1)
    have hge : 0 ≤ x (n + 1) := by rcases hinc n with h | h <;> linarith
    have hz0 : z ≠ 0 := by
      intro h; apply hne (n + 1) (by omega); rw [hz, h]; simp
    have hz1 : (0 : ℤ) ≤ z := by exact_mod_cast hz ▸ hge
    have : (1 : ℤ) ≤ z := by omega
    rw [hz]; exact_mod_cast this

theorem partiel2526_ne_top_nat {t : WithTop ℕ} (ht : t ≠ ⊤) :
    ∃ j : ℕ, t = (j : WithTop ℕ) ∧ t.untopA = j := by
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp ht
  have hj' : t = (j : WithTop ℕ) := by rw [Nat.cast_withTop]; exact hj.symm
  exact ⟨j, hj', partiel2526_untopA_of_eq hj'⟩

/-! ## The walk -/

section Walk

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem partiel2526_walk_increment (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    simpleWalkPath Z (n + 1) ω - simpleWalkPath Z n ω = Z n ω :=
  congrFun (simpleWalkPath_increment Z n) ω

/-- The fair simple walk returns to `0` after time `1` almost surely. -/
theorem partiel2526_walk_returns (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (p : unitInterval) (hp : (p : ℝ) = 1 / 2)
    (hl : ∀ k, HasLaw (Z k) (bernoulliMeasure 1 (-1) p) P) :
    ∀ᵐ ω ∂P, hittingAfter (simpleWalkPath Z) {(0 : ℝ)} 1 ω ≠ ⊤ := by
  set E := {ω | hittingAfter (simpleWalkPath Z) {(0 : ℝ)} 1 ω = ⊤} with hEdef
  have hp0 : 0 < (p : ℝ) := by rw [hp]; norm_num
  have hsign := (source_ruin_signed_stakes P Z hm hi p hl).2.1
  -- the bound `P(E) ≤ 2/(b+1)`
  have hbound : ∀ b : ℕ, 0 < b → P.real E ≤ 2 / ((b : ℝ) + 1) := by
    intro b hb
    have gu := (source_ruin_geometric_exit_time P Z hm hi p hp0 hl 1 b one_pos hb).2.1
    have gd := (source_ruin_geometric_exit_time P Z hm hi p hp0 hl b 1 hb one_pos).2.1
    have fu := source_ruin_fair_probability_and_duration P Z hm hi p hp hl 1 b one_pos hb
    have fd := source_ruin_fair_probability_and_duration P Z hm hi p hp hl b 1 hb one_pos
    dsimp only at gu gd fu fd
    simp only [Nat.cast_one] at gu gd fu fd
    obtain ⟨-, -, -, -, -, -, -, -, hpu, -⟩ := fu
    obtain ⟨-, -, -, -, -, -, -, hsum, hpu', -⟩ := fd
    have hsub : E ≤ᵐ[P]
        ({ω | stoppedValue (simpleWalkPath Z) (hittingAfter (simpleWalkPath Z)
            {-(1 : ℝ), (b : ℝ)} 1) ω = (b : ℝ)} ∪
          {ω | stoppedValue (simpleWalkPath Z) (hittingAfter (simpleWalkPath Z)
            {-(b : ℝ), (1 : ℝ)} 1) ω = -(b : ℝ)}) := by
      filter_upwards [hsign, gu, gd] with ω hz hu hd hE
      simp only [hEdef, Set.mem_ofPred_eq, hittingAfter_eq_top_iff, Set.mem_singleton_iff] at hE
      have hx0 : simpleWalkPath Z 0 ω = 0 := by simp
      have hinc : ∀ n, simpleWalkPath Z (n + 1) ω - simpleWalkPath Z n ω = 1 ∨
          simpleWalkPath Z (n + 1) ω - simpleWalkPath Z n ω = -1 := fun n => by
        rw [partiel2526_walk_increment]; exact hz n
      have hne : ∀ n, 1 ≤ n → simpleWalkPath Z n ω ≠ 0 := fun n hn => hE n (by exact_mod_cast hn)
      have hS1 : simpleWalkPath Z 1 ω = Z 0 ω := by simp [simpleWalkPath]
      rcases hz 0 with h0 | h0
      · -- the walk stays `≥ 1`
        left
        have hpos := partiel2526_path_positive (fun n => simpleWalkPath Z n ω) hx0 hinc
          (by simp [hS1, h0]) hne
        obtain ⟨-, hfin, hval⟩ := hu
        obtain ⟨j, hj, hju⟩ := partiel2526_ne_top_nat hfin
        have hj1 : 1 ≤ j := by
          have := le_hittingAfter (u := simpleWalkPath Z) (s := {-(1 : ℝ), (b : ℝ)}) (n := 1) ω
          rw [hj, Nat.cast_withTop] at this
          exact WithTop.coe_le_coe.mp this
        simp only [Set.mem_ofPred_eq]
        rcases hval with hv | hv
        · exfalso
          have := hpos j hj1
          simp only [stoppedValue, hju] at hv
          linarith
        · exact hv
      · -- the walk stays `≤ -1`
        right
        have hneg := partiel2526_path_positive (fun n => -simpleWalkPath Z n ω) (by simp)
          (fun n => by rcases hinc n with h | h <;> [right; left] <;> linarith)
          (by simp [hS1, h0]) (fun n hn => by simpa using hne n hn)
        obtain ⟨-, hfin, hval⟩ := hd
        obtain ⟨j, hj, hju⟩ := partiel2526_ne_top_nat hfin
        have hj1 : 1 ≤ j := by
          have := le_hittingAfter (u := simpleWalkPath Z) (s := {-(b : ℝ), (1 : ℝ)}) (n := 1) ω
          rw [hj, Nat.cast_withTop] at this
          exact WithTop.coe_le_coe.mp this
        simp only [Set.mem_ofPred_eq]
        rcases hval with hv | hv
        · exact hv
        · exfalso
          have := hneg j hj1
          simp only [stoppedValue, hju] at hv
          linarith
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    calc P.real E ≤ P.real
          ({ω | stoppedValue (simpleWalkPath Z) (hittingAfter (simpleWalkPath Z)
            {-(1 : ℝ), (b : ℝ)} 1) ω = (b : ℝ)} ∪
          {ω | stoppedValue (simpleWalkPath Z) (hittingAfter (simpleWalkPath Z)
            {-(b : ℝ), (1 : ℝ)} 1) ω = -(b : ℝ)}) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
      _ ≤ _ := measureReal_union_le _ _
      _ = 2 / ((b : ℝ) + 1) := by
          have e2 : P.real {ω | stoppedValue (simpleWalkPath Z) (hittingAfter (simpleWalkPath Z)
              {-(b : ℝ), (1 : ℝ)} 1) ω = -(b : ℝ)} = 1 - (b : ℝ) / (b + 1) := by linarith
          rw [hpu, e2]
          field_simp
          ring
  have hzero : P.real E = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨b, hb⟩ := exists_nat_gt (2 / ε)
    have hb0 : 0 < b := by
      have : (0 : ℝ) < b := lt_trans (by positivity) hb
      exact_mod_cast this
    have h := hbound b hb0
    have hlt : 2 / ((b : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hb
      nlinarith
    linarith
  have hE0 : P E = 0 := (measureReal_eq_zero_iff (measure_ne_top P E)).mp hzero
  rw [ae_iff]
  simpa [hEdef] using hE0

/-- Solution lines 588–593 (and question 5, lines 215–216): for the simple
symmetric walk `M` (`M_0 = 0`, `M_n = Z_1+⋯+Z_n`, i.i.d. fair `±1` steps) and
`T = inf{n ≥ 1 : M_n = 0}`: `M` is a square-integrable martingale, `T` a
stopping time, `T < ∞` a.s., `E(T) = ∞` (`T ∉ L¹`), `M_T = 0` (so `M_T ∈ L²`),
`⟨M⟩_n = n`, and `⟨M⟩_T = T ∉ L¹`. -/
theorem source_partiel2526_wald_walk_example (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (p : unitInterval) (hp : (p : ℝ) = 1 / 2)
    (hl : ∀ k, HasLaw (Z k) (bernoulliMeasure 1 (-1) p) P) :
    let S := simpleWalkPath Z
    let F := Filtration.natural S
      (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable)
    let T := hittingAfter S {(0 : ℝ)} 1
    (∀ ω, S 0 ω = 0) ∧ (∀ n ω, S n ω = ∑ k ∈ Finset.range n, Z k ω) ∧
    Martingale S F P ∧ (∀ n, MemLp (S n) 2 P) ∧ IsStoppingTime F T ∧
    (∀ᵐ ω ∂P, T ω ≠ ⊤) ∧
    ¬ Integrable (fun ω => (((T ω).untopD 0 : ℕ) : ℝ)) P ∧
    (∀ᵐ ω ∂P, stoppedValue S T ω = 0) ∧ MemLp (stoppedValue S T) 2 P ∧
    (∀ n, obliqueBracket F P S n =ᵐ[P] fun _ => (n : ℝ)) ∧
    stoppedValue (obliqueBracket F P S) T =ᵐ[P] (fun ω => (((T ω).untopD 0 : ℕ) : ℝ)) ∧
    ¬ Integrable (stoppedValue (obliqueBracket F P S) T) P := by
  intro S F T
  obtain ⟨-, -, hstakes⟩ := source_ruin_signed_stakes P Z hm hi p hl
  have h2 : ∀ k, MemLp (Z k) 2 P := fun k => (hstakes k).2.2.1
  have hmean : ∀ k, ∫ ω, Z k ω ∂P = 0 := fun k => by
    rw [(hstakes k).2.2.2.1, hp]; norm_num
  have hvar : ∀ k, variance (Z k) P = 1 ^ 2 := fun k => by
    rw [(hstakes k).2.2.2.2, hp]; norm_num
  obtain ⟨hMart, hML2, hBr⟩ := source_walk_bracket P Z hm hi h2 0 1 hmean hvar
  have hMS : (fun n ω => simpleWalkPath Z n ω - (n : ℝ) * 0) = S := by
    funext n ω; simp [S]
  rw [hMS] at hMart hBr
  replace hML2 : ∀ n, MemLp (S n) 2 P := fun n => by simpa [S] using hML2 n
  have hBr' : ∀ n, obliqueBracket F P S n =ᵐ[P] fun _ => (n : ℝ) := fun n =>
    (hBr n).mono fun ω h => by rw [h]; ring
  have hT : IsStoppingTime F T :=
    (Filtration.stronglyAdapted_natural _).adapted.isStoppingTime_hittingAfter
      (measurableSet_singleton _)
  have hfin : ∀ᵐ ω ∂P, T ω ≠ ⊤ := partiel2526_walk_returns P Z hm hi p hp hl
  have hzero : ∀ᵐ ω ∂P, stoppedValue S T ω = 0 := by
    filter_upwards [hfin] with ω hω
    have := hittingAfter_mem_set_of_ne_top hω
    simpa [stoppedValue] using this
  have hTL2 : MemLp (stoppedValue S T) 2 P :=
    (memLp_congr_ae (hzero.mono fun ω h => by simp [h])).mpr (memLp_const (0 : ℝ))
  have hBT : stoppedValue (obliqueBracket F P S) T =ᵐ[P]
      (fun ω => (((T ω).untopD 0 : ℕ) : ℝ)) := by
    filter_upwards [ae_all_iff.mpr hBr', hfin] with ω hω ht
    obtain ⟨j, hj, hju⟩ := partiel2526_ne_top_nat ht
    simp only [stoppedValue, hju]
    rw [hω j, hj, Nat.cast_withTop, WithTop.untopD_coe]
  have hnot : ¬ Integrable (fun ω => (((T ω).untopD 0 : ℕ) : ℝ)) P := by
    intro hLi
    have hBi : Integrable (stoppedValue (obliqueBracket F P S) T) P := hLi.congr hBT.symm
    obtain ⟨-, -, hE2, -⟩ := wald_source F S hMart hML2 hT hfin hBi
    have hl0 : ∫ ω, stoppedValue S T ω ^ 2 ∂P = 0 := by
      rw [integral_congr_ae (hzero.mono fun ω h => by simp [h] : _ =ᵐ[P] fun _ => (0 : ℝ))]
      simp
    have hs0 : ∫ ω, S 0 ω ^ 2 ∂P = 0 := by simp [S]
    rw [hl0, hs0, zero_add, integral_congr_ae hBT] at hE2
    have hge : ∫ ω, (1 : ℝ) ∂P ≤ ∫ ω, (((T ω).untopD 0 : ℕ) : ℝ) ∂P := by
      refine integral_mono_ae (integrable_const _) hLi ?_
      filter_upwards [hfin] with ω ht
      obtain ⟨j, hj, -⟩ := partiel2526_ne_top_nat ht
      have h1 := le_hittingAfter (u := S) (s := {(0 : ℝ)}) (n := 1) ω
      change (1 : WithTop ℕ) ≤ T ω at h1
      rw [hj] at h1 ⊢
      rw [Nat.cast_withTop, WithTop.untopD_coe]
      have : 1 ≤ j := by exact_mod_cast h1
      exact_mod_cast this
    simp at hge
    linarith
  refine ⟨fun ω => by simp [S], fun n ω => rfl, hMart, hML2, hT, hfin, hnot, hzero, hTL2,
    hBr', hBT, fun hi' => hnot (hi'.congr hBT)⟩

end Walk

/-! ## Question 5 on an explicit probability space -/

/-- The fair parameter. -/
def partiel2526FairParam : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Question 5 (lines 215–216): one can have both `M_T ∈ L²` and `⟨M⟩_T ∉ L¹`
(with `T < ∞` a.s.): the simple symmetric walk on the product space
`(ℝ^ℕ, ⊗ ½(δ₁+δ₋₁))` with its first return time to `0`. -/
theorem source_partiel2526_wald_L2_terminal_nonintegrable_bracket :
    let P : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ => bernoulliMeasure (1 : ℝ) (-1) partiel2526FairParam)
    let Z : ℕ → (ℕ → ℝ) → ℝ := fun k ω => ω k
    let S := simpleWalkPath Z
    let F := Filtration.natural S
      (fun n => (simpleWalkPath_measurable Z (fun k => measurable_pi_apply k) n).stronglyMeasurable)
    let T := hittingAfter S {(0 : ℝ)} 1
    Martingale S F P ∧ (∀ n, MemLp (S n) 2 P) ∧ IsStoppingTime F T ∧
    (∀ᵐ ω ∂P, T ω ≠ ⊤) ∧ MemLp (stoppedValue S T) 2 P ∧
    ¬ Integrable (stoppedValue (obliqueBracket F P S) T) P := by
  intro P Z S F T
  have hm : ∀ k, Measurable (Z k) := fun k => measurable_pi_apply k
  have hi : iIndepFun Z P := iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hl : ∀ k, HasLaw (Z k) (bernoulliMeasure 1 (-1) partiel2526FairParam) P := fun k =>
    ⟨(hm k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  obtain ⟨-, -, hMart, hML2, hT, hfin, -, -, hTL2, -, -, hnot⟩ :=
    source_partiel2526_wald_walk_example P Z hm hi partiel2526FairParam rfl hl
  exact ⟨hMart, hML2, hT, hfin, hTL2, hnot⟩

end ProSto.Martingales
