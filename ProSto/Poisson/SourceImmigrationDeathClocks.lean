import ProSto.Poisson.CountableExponentialClockFiniteIndex
import ProSto.Poisson.CompetingExponentialClockIntegral
import ProSto.Poisson.SourcePoissonClockNonexplosion

/-! ch-poisson.tex 2128–2143 (file M/M/∞, first step from `{X_0 = n}`).
`A ~ Exp(λ)` is the arrival time of a new atom and `V_1,…,V_n ~ Exp(μ)` the
survival times of the `n` initial atoms, all independent. With
`W = min(V_1,…,V_n)` and `T = min(A, W)`:
`T ~ Exp(λ + nμ)`, `P(T = A) = λ/(λ+nμ)`, `P(T = W) = nμ/(λ+nμ)`;
moreover `T` is independent of the event `{T = A}` (renewal of the
construction).  For `n = 0` only `A` is present: `T = A ~ Exp(λ)`.
The family `A, V_1, …, V_n` is encoded as `Fin.cons A V : Fin (n+1) → Ω → ℝ`. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

/-- `W = min(V_1,…,V_n)` (real minimum, `n ≥ 1`). -/
def sourceImmigrationW {Ω : Type*} {n : ℕ} (hn : 1 ≤ n) (V : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (fun k => V k ω)

/-- `T = min(A, W)`. -/
def sourceImmigrationT {Ω : Type*} {n : ℕ} (hn : 1 ≤ n) (A : Ω → ℝ) (V : Fin n → Ω → ℝ)
    (ω : Ω) : ℝ := min (A ω) (sourceImmigrationW hn V ω)

/-- The rates of the family `A, V_1, …, V_n`. -/
def sourceImmigrationRates (lam mu : ℝ) (n : ℕ) : Fin (n + 1) → ℝ :=
  Fin.cons lam (fun _ => mu)

theorem sourceImmigrationRates_sum (lam mu : ℝ) (n : ℕ) :
    ∑ i, sourceImmigrationRates lam mu n i = lam + n * mu := by
  simp [sourceImmigrationRates, Fin.sum_cons]

section
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

private theorem family_law (lam mu : ℝ) {n : ℕ} (A : Ω → ℝ) (V : Fin n → Ω → ℝ)
    (hA : HasLaw A (expMeasure lam) P) (hV : ∀ k, HasLaw (V k) (expMeasure mu) P) :
    ∀ i, HasLaw ((Fin.cons A V : Fin (n + 1) → Ω → ℝ) i)
      (expMeasure (sourceImmigrationRates lam mu n i)) P := by
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa [sourceImmigrationRates] using hA
  · simpa [sourceImmigrationRates] using hV k

private theorem family_meas {n : ℕ} (A : Ω → ℝ) (V : Fin n → Ω → ℝ)
    (hAm : Measurable A) (hVm : ∀ k, Measurable (V k)) :
    ∀ i, Measurable ((Fin.cons A V : Fin (n + 1) → Ω → ℝ) i) := by
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa using hAm
  · simpa using hVm k

private theorem rates_pos {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu) (n : ℕ) :
    ∀ i, 0 < sourceImmigrationRates lam mu n i := by
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa [sourceImmigrationRates] using hl
  · simpa [sourceImmigrationRates] using hm

/-- Pathwise: for nonnegative clocks, `T` is the indexed infimum of the family. -/
private theorem T_eq_indexed {n : ℕ} (hn : 1 ≤ n) (A : Ω → ℝ) (V : Fin n → Ω → ℝ) (ω : Ω)
    (h0 : ∀ i, 0 ≤ (Fin.cons A V : Fin (n + 1) → Ω → ℝ) i ω) :
    sourceImmigrationT hn A V ω = indexedClockMinimumReal (Fin.cons A V : Fin (n + 1) → Ω → ℝ) ω := by
  set U : Fin (n + 1) → Ω → ℝ := Fin.cons A V
  set m := sourceImmigrationT hn A V ω
  have hA0 : 0 ≤ A ω := by simpa [U] using h0 0
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
    (fun k => V k ω)
  have hW0 : 0 ≤ sourceImmigrationW hn V ω := by
    unfold sourceImmigrationW; rw [hk]; simpa [U] using h0 k.succ
  have hm0 : 0 ≤ m := le_min hA0 hW0
  have hle : ∀ i, m ≤ U i ω := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [U, m, sourceImmigrationT]
    · simp only [U, Fin.cons_succ, m, sourceImmigrationT]
      exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
  have hatt : ∃ i, U i ω = m := by
    by_cases hc : A ω ≤ sourceImmigrationW hn V ω
    · exact ⟨0, by simp [U, m, sourceImmigrationT, min_eq_left hc]⟩
    · refine ⟨k.succ, ?_⟩
      simp only [U, Fin.cons_succ, m, sourceImmigrationT, min_eq_right (le_of_not_ge hc)]
      unfold sourceImmigrationW; rw [hk]
  have hinf : (⨅ i, ENNReal.ofReal (U i ω)) = ENNReal.ofReal m := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := hatt; exact (iInf_le _ i).trans (by rw [hi])
    · exact le_iInf fun i => ENNReal.ofReal_le_ofReal (hle i)
  unfold indexedClockMinimumReal indexedClockMinimumENNReal
  rw [hinf, ENNReal.toReal_ofReal hm0]

/-- Lines 2133–2142, `n ≥ 1`: `T ~ Exp(λ+nμ)`, `P(T=A) = λ/(λ+nμ)`,
`P(T=W) = nμ/(λ+nμ)`, and `T` is independent of the event `{T = A}`. -/
theorem source_immigration_first_step_law (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu)
    {n : ℕ} (hn : 1 ≤ n) (A : Ω → ℝ) (V : Fin n → Ω → ℝ)
    (hAm : Measurable A) (hVm : ∀ k, Measurable (V k))
    (hA : HasLaw A (expMeasure lam) P) (hV : ∀ k, HasLaw (V k) (expMeasure mu) P)
    (hind : iIndepFun (Fin.cons A V : Fin (n + 1) → Ω → ℝ) P) :
    HasLaw (sourceImmigrationT hn A V) (expMeasure (lam + n * mu)) P ∧
    P {ω | sourceImmigrationT hn A V ω = A ω} = ENNReal.ofReal (lam / (lam + n * mu)) ∧
    P {ω | sourceImmigrationT hn A V ω = sourceImmigrationW hn V ω} =
      ENNReal.ofReal (n * mu / (lam + n * mu)) ∧
    IndepFun (sourceImmigrationT hn A V)
      (fun ω => decide (sourceImmigrationT hn A V ω = A ω)) P := by
  set U : Fin (n + 1) → Ω → ℝ := Fin.cons A V
  set r := sourceImmigrationRates lam mu n
  have hUl := family_law P lam mu A V hA hV
  have hUm := family_meas A V hAm hVm
  have hr := rates_pos hl hm n
  have hsum : ∑ i, r i = lam + n * mu := sourceImmigrationRates_sum lam mu n
  have htot : 0 < lam + n * mu := by positivity
  have hnn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ U i ω :=
    ae_all_iff.2 fun i => exponential_law_nonnegative_ae P (U i) (r i) (hUl i)
  have hTeq : sourceImmigrationT hn A V =ᵐ[P] indexedClockMinimumReal U := by
    filter_upwards [hnn] with ω h using T_eq_indexed hn A V ω h
  -- Law of T.
  have hlaw : HasLaw (sourceImmigrationT hn A V) (expMeasure (lam + n * mu)) P := by
    have := finite_clock_minimumReal_hasLaw P r hr U hUl hUm hind
    rw [hsum] at this
    exact this.congr hTeq
  -- `{A < W}` is exactly the strict-winner event of the clock `A`.
  have hwin : {ω | A ω < sourceImmigrationW hn V ω} = finiteStrictWinnerEvent U 0 := by
    ext ω
    simp only [mem_ofPred_eq, finiteStrictWinnerEvent, sourceImmigrationW, Finset.lt_inf'_iff,
      Finset.mem_univ, true_implies]
    constructor
    · intro h z hz
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hz
      simpa [U] using h j
    · intro h j
      simpa [U] using h j.succ (Fin.succ_ne_zero j)
  have hpwin : P {ω | A ω < sourceImmigrationW hn V ω} = ENNReal.ofReal (lam / (lam + n * mu)) := by
    rw [hwin, finite_strict_winner_probability P r hr U hUl hind 0, hsum]
    simp [r, sourceImmigrationRates]
  -- Ties `A = W` are null.
  have htie : P {ω | A ω = sourceImmigrationW hn V ω} = 0 := by
    have hsub : {ω | A ω = sourceImmigrationW hn V ω} ⊆ ⋃ j : Fin n, {ω | U 0 ω = U j.succ ω} := by
      intro ω hω
      obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
        (fun k => V k ω)
      simp only [mem_ofPred_eq, sourceImmigrationW] at hω
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨k, by simpa [U, hk] using hω⟩
    refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
    exact finite_pair_tie_zero P r hr U hUl hUm hind (Fin.succ_ne_zero j).symm
  have hWm : Measurable (sourceImmigrationW hn V) := by
    have e : sourceImmigrationW hn V =
        Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) V := by
      funext ω; unfold sourceImmigrationW; rw [Finset.inf'_apply]
    rw [e]
    exact Finset.inf'_induction _ _ (p := Measurable) (fun f hf g hg => hf.inf hg) (fun k _ => hVm k)
  have hmeasLt : MeasurableSet {ω | A ω < sourceImmigrationW hn V ω} := measurableSet_lt hAm hWm
  have hmeasEq : MeasurableSet {ω | A ω = sourceImmigrationW hn V ω} := measurableSet_eq_fun hAm hWm
  -- `{T = A} = {A ≤ W}` and `{T = W} = {W ≤ A}`.
  have hTA : {ω | sourceImmigrationT hn A V ω = A ω} = {ω | A ω ≤ sourceImmigrationW hn V ω} := by
    ext ω; simp [sourceImmigrationT]
  have hTW : {ω | sourceImmigrationT hn A V ω = sourceImmigrationW hn V ω} =
      {ω | A ω < sourceImmigrationW hn V ω}ᶜ := by
    ext ω; simp [sourceImmigrationT]
  have hPA : P {ω | sourceImmigrationT hn A V ω = A ω} = ENNReal.ofReal (lam / (lam + n * mu)) := by
    rw [hTA]
    have hun : {ω | A ω ≤ sourceImmigrationW hn V ω} =
        {ω | A ω < sourceImmigrationW hn V ω} ∪ {ω | A ω = sourceImmigrationW hn V ω} := by
      ext ω; simp [le_iff_lt_or_eq]
    rw [hun]
    refine le_antisymm ((measure_union_le _ _).trans (by rw [htie, add_zero, hpwin])) ?_
    rw [← hpwin]; exact measure_mono subset_union_left
  have hPW : P {ω | sourceImmigrationT hn A V ω = sourceImmigrationW hn V ω} =
      ENNReal.ofReal (n * mu / (lam + n * mu)) := by
    rw [hTW, prob_compl_eq_one_sub hmeasLt, hpwin]
    have h1 : n * mu / (lam + n * mu) = 1 - lam / (lam + n * mu) := by
      field_simp; ring
    rw [h1, ENNReal.ofReal_sub _ (div_nonneg hl.le htot.le), ENNReal.ofReal_one]
  refine ⟨hlaw, hPA, hPW, ?_⟩
  -- Independence: transfer from the finite winner-index theorem.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let : MeasurableSpace (Option (Fin (m + 1 + 1))) := ⊤
  have : MeasurableSingletonClass (Option (Fin (m + 1 + 1))) := ⟨fun _ => trivial⟩
  have hI := finite_clock_minimumReal_indep_winnerIndex P r hr U hUl hUm hind
  have hcomp := hI.comp (measurable_id) (show Measurable (fun o : Option (Fin (m + 1 + 1)) =>
    decide (o = some 0)) from measurable_from_top)
  refine hcomp.congr hTeq.symm ?_
  -- `{T = A}` agrees a.s. with `{winner = 0}`.
  have hnotie : ∀ᵐ ω ∂P, A ω ≠ sourceImmigrationW hn V ω := by
    rw [ae_iff]; simpa using htie
  filter_upwards [hnotie] with ω hne
  simp only [Function.comp_apply, id]
  have hiff : sourceImmigrationT hn A V ω = A ω ↔ finiteClockWinnerIndex U ω = some 0 := by
    rw [finiteClockWinnerIndex_eq_some_iff, ← hwin]
    simp only [mem_ofPred_eq, sourceImmigrationT, min_eq_left_iff]
    exact ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
  exact Bool.decide_congr hiff.symm

/-- Line 2143, `n = 0`: only `A` is present, `T = A ~ Exp(λ)`, and the jump is
upward with probability `1 = λ/(λ+0·μ)`. -/
theorem source_immigration_first_step_zero (lam mu : ℝ) (A : Ω → ℝ)
    (hA : HasLaw A (expMeasure lam) P) :
    HasLaw A (expMeasure (lam + (0 : ℕ) * mu)) P ∧ (0 < lam → lam / (lam + (0 : ℕ) * mu) = 1) := by
  refine ⟨by simpa using hA, fun hl => by simp [hl.ne']⟩

/-! ### The atom-count process of lines 2123–2132 -/

/-- Arrival time of the `j`-th new atom (`j = 0` first): `E_0 + ⋯ + E_j`. -/
def immigrationArrival {Ω : Type*} (E : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), E i ω

/-- Line 2127: `X_t` = number of atoms present at time `t`: initial atoms
(survival times `V_k`) still alive, plus arrived atoms (arrival `S_j`,
lifetime `L_j`) not yet disintegrated. -/
def immigrationCount {Ω : Type*} {n : ℕ} (V : Fin n → Ω → ℝ) (E L : ℕ → Ω → ℝ)
    (t : ℝ) (ω : Ω) : ℕ :=
  (Finset.univ.filter (fun k => t < V k ω)).card +
    Set.ncard {j : ℕ | immigrationArrival E j ω ≤ t ∧ t < immigrationArrival E j ω + L j ω}

private theorem arrival_ge_first {Ω : Type*} (E : ℕ → Ω → ℝ) (ω : Ω) (hE : ∀ j, 0 < E j ω)
    (j : ℕ) (hj : 1 ≤ j) : E 0 ω < immigrationArrival E j ω := by
  unfold immigrationArrival
  rw [Finset.sum_range_succ']
  have : 0 < ∑ i ∈ Finset.range j, E (i + 1) ω :=
    Finset.sum_pos (fun i _ => hE _) (Finset.nonempty_range_iff.2 (by omega))
  linarith

private theorem arrival_zero {Ω : Type*} (E : ℕ → Ω → ℝ) (ω : Ω) :
    immigrationArrival E 0 ω = E 0 ω := by simp [immigrationArrival]

/-- Pathwise form of lines 2128–2132 (with `A = E_0`, `n ≥ 1`), on an outcome
with positive clocks, pairwise distinct survival times and `A ≠ W`:
`X_0 = n`, `X_t = n` on `[0,T)`, `X_T = n-1` if `T = W`, `X_T = n+1` if `T = A`. -/
theorem immigration_first_step_pathwise {Ω : Type*} {n : ℕ} (hn : 1 ≤ n) (V : Fin n → Ω → ℝ)
    (E L : ℕ → Ω → ℝ) (ω : Ω) (hE : ∀ j, 0 < E j ω) (hL : 0 < L 0 ω) (hV : ∀ k, 0 < V k ω)
    (hdist : ∀ k k', k ≠ k' → V k ω ≠ V k' ω) (hAW : E 0 ω ≠ sourceImmigrationW hn V ω) :
    immigrationCount V E L 0 ω = n ∧
    (∀ t, 0 ≤ t → t < sourceImmigrationT hn (E 0) V ω → immigrationCount V E L t ω = n) ∧
    (sourceImmigrationT hn (E 0) V ω = sourceImmigrationW hn V ω →
      immigrationCount V E L (sourceImmigrationT hn (E 0) V ω) ω = n - 1) ∧
    (sourceImmigrationT hn (E 0) V ω = E 0 ω →
      immigrationCount V E L (sourceImmigrationT hn (E 0) V ω) ω = n + 1) := by
  set W := sourceImmigrationW hn V ω
  set T := sourceImmigrationT hn (E 0) V ω
  have hWle : ∀ k, W ≤ V k ω := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  obtain ⟨k0, -, hk0⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
    (fun k => V k ω)
  have hWk0 : W = V k0 ω := hk0
  -- no arrived atom present strictly before the first arrival
  have hnoarr : ∀ t, t < E 0 ω →
      {j : ℕ | immigrationArrival E j ω ≤ t ∧ t < immigrationArrival E j ω + L j ω} = ∅ := by
    intro t ht
    ext j
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hj
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; rw [arrival_zero] at hj; linarith
    · have := arrival_ge_first E ω hE j h; linarith
  have hallV : ∀ t, t < W → (Finset.univ.filter (fun k => t < V k ω)).card = n := by
    intro t ht
    rw [Finset.filter_true_of_mem (fun k _ => lt_of_lt_of_le ht (hWle k)), Finset.card_univ,
      Fintype.card_fin]
  have hcount_before : ∀ t, t < T → immigrationCount V E L t ω = n := by
    intro t ht
    have h1 : t < E 0 ω := lt_of_lt_of_le ht (min_le_left _ _)
    have h2 : t < W := lt_of_lt_of_le ht (min_le_right _ _)
    unfold immigrationCount; rw [hallV t h2, hnoarr t h1, Set.ncard_empty, add_zero]
  have hT0 : 0 < T := lt_min (hE 0) (by show 0 < W; rw [hWk0]; exact hV k0)
  refine ⟨hcount_before 0 hT0, fun t _ ht => hcount_before t ht, fun hTW => ?_, fun hTA => ?_⟩
  · -- `T = W < A`: exactly the minimiser `k0` has died, no arrival yet
    have hWA : W < E 0 ω := by
      have : W ≤ E 0 ω := by rw [← hTW]; exact min_le_left _ _
      exact lt_of_le_of_ne this (Ne.symm hAW)
    rw [hTW]
    unfold immigrationCount
    rw [hnoarr W hWA, Set.ncard_empty, add_zero]
    have hfil : Finset.univ.filter (fun k => W < V k ω) = Finset.univ.erase k0 := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro h hk; subst hk; rw [hWk0] at h; exact lt_irrefl _ h
      · intro hk; rw [hWk0]
        exact lt_of_le_of_ne (hWk0 ▸ hWle k) (hdist k0 k (Ne.symm hk))
    rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · -- `T = A < W`: all initial atoms alive, exactly the first new atom present
    have hAW' : E 0 ω < W := by
      have : E 0 ω ≤ W := by rw [← hTA]; exact min_le_right _ _
      exact lt_of_le_of_ne this hAW
    rw [hTA]
    unfold immigrationCount
    rw [hallV _ hAW']
    have hset : {j : ℕ | immigrationArrival E j ω ≤ E 0 ω ∧
        E 0 ω < immigrationArrival E j ω + L j ω} = {0} := by
      ext j
      simp only [mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨h1, -⟩
        by_contra hj
        have := arrival_ge_first E ω hE j (Nat.pos_of_ne_zero hj); linarith
      · rintro rfl; rw [arrival_zero]; exact ⟨le_rfl, by linarith⟩
    rw [hset, Set.ncard_singleton]

/-- Lines 2128–2142 for the actual model: arrival waits `E_j ~ Exp(λ)`,
lifetimes `L_j ~ Exp(μ)`, survival times `V_k ~ Exp(μ)` of the `n ≥ 1` initial
atoms, with `A = E_0, V_1, …, V_n` independent. Almost surely `X_0 = n`,
`X_t = n` on `[0,T)`, `X_T = n-1` on `{T = W}` and `X_T = n+1` on `{T = A}`;
and `T ~ Exp(λ+nμ)`, `P(T=A) = λ/(λ+nμ)`, `P(T=W) = nμ/(λ+nμ)`, `T` independent
of `{T = A}`. -/
theorem source_immigration_first_step {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu)
    {n : ℕ} (hn : 1 ≤ n) (V : Fin n → Ω → ℝ) (E L : ℕ → Ω → ℝ)
    (hEm : ∀ j, Measurable (E j)) (hVm : ∀ k, Measurable (V k))
    (hE : ∀ j, HasLaw (E j) (expMeasure lam) P) (hL : ∀ j, HasLaw (L j) (expMeasure mu) P)
    (hV : ∀ k, HasLaw (V k) (expMeasure mu) P)
    (hind : iIndepFun (Fin.cons (E 0) V : Fin (n + 1) → Ω → ℝ) P) :
    (∀ᵐ ω ∂P, immigrationCount V E L 0 ω = n ∧
      (∀ t, 0 ≤ t → t < sourceImmigrationT hn (E 0) V ω → immigrationCount V E L t ω = n) ∧
      (sourceImmigrationT hn (E 0) V ω = sourceImmigrationW hn V ω →
        immigrationCount V E L (sourceImmigrationT hn (E 0) V ω) ω = n - 1) ∧
      (sourceImmigrationT hn (E 0) V ω = E 0 ω →
        immigrationCount V E L (sourceImmigrationT hn (E 0) V ω) ω = n + 1)) ∧
    HasLaw (sourceImmigrationT hn (E 0) V) (expMeasure (lam + n * mu)) P ∧
    P {ω | sourceImmigrationT hn (E 0) V ω = E 0 ω} = ENNReal.ofReal (lam / (lam + n * mu)) ∧
    P {ω | sourceImmigrationT hn (E 0) V ω = sourceImmigrationW hn V ω} =
      ENNReal.ofReal (n * mu / (lam + n * mu)) ∧
    IndepFun (sourceImmigrationT hn (E 0) V)
      (fun ω => decide (sourceImmigrationT hn (E 0) V ω = E 0 ω)) P := by
  have hlaw := source_immigration_first_step_law P lam mu hl hm hn (E 0) V (hEm 0) hVm (hE 0) hV hind
  refine ⟨?_, hlaw⟩
  set U : Fin (n + 1) → Ω → ℝ := Fin.cons (E 0) V
  set r := sourceImmigrationRates lam mu n
  have hUl := family_law P lam mu (E 0) V (hE 0) hV
  have hUm := family_meas (E 0) V (hEm 0) hVm
  have hr := rates_pos hl hm n
  have hEpos := sourcePoisson_wait_positive_ae P E lam hl hE
  have hLpos := sourcePoisson_wait_positive_ae P L mu hm hL
  have hVpos : ∀ᵐ ω ∂P, ∀ k, 0 < V k ω := ae_all_iff.2 fun k => by
    filter_upwards [sourcePoisson_wait_positive_ae P (fun _ => V k) mu hm (fun _ => hV k)] with ω h
    exact h 0
  have hdist : ∀ᵐ ω ∂P, ∀ k k' : Fin n, k ≠ k' → V k ω ≠ V k' ω := by
    have : ∀ k k' : Fin n, ∀ᵐ ω ∂P, k ≠ k' → V k ω ≠ V k' ω := by
      intro k k'
      by_cases hkk : k = k'
      · exact ae_of_all _ fun _ h => absurd hkk h
      · have h0 := finite_pair_tie_zero P r hr U hUl hUm hind
          (show k.succ ≠ k'.succ from fun h => hkk (Fin.succ_injective _ h))
        rw [measure_eq_zero_iff_ae_notMem] at h0
        filter_upwards [h0] with ω hω _
        simpa [U] using hω
    exact ae_all_iff.2 fun k => ae_all_iff.2 fun k' => this k k'
  have htie : ∀ᵐ ω ∂P, E 0 ω ≠ sourceImmigrationW hn V ω := by
    have hsub : {ω | E 0 ω = sourceImmigrationW hn V ω} ⊆
        ⋃ j : Fin n, {ω | U 0 ω = U j.succ ω} := by
      intro ω hω
      obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
        (fun k => V k ω)
      simp only [mem_ofPred_eq, sourceImmigrationW] at hω
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨k, by simpa [U, hk] using hω⟩
    have h0 : P {ω | E 0 ω = sourceImmigrationW hn V ω} = 0 :=
      measure_mono_null hsub (measure_iUnion_null fun j =>
        finite_pair_tie_zero P r hr U hUl hUm hind (Fin.succ_ne_zero j).symm)
    rw [measure_eq_zero_iff_ae_notMem] at h0
    filter_upwards [h0] with ω hω using hω
  filter_upwards [hEpos, hLpos, hVpos, hdist, htie] with ω h1 h2 h3 h4 h5
  exact immigration_first_step_pathwise hn V E L ω h1 (h2 0) h3 h4 h5

end

end ProSto.Poisson
