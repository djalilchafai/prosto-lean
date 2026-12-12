import ProSto.Martingales.SourceUpcrossingConstruction
import ProSto.Martingales.UpcrossingSourceTheorem

/-!
# Doob's upcrossing inequality, following the source proof

Source: `ch-martingales.tex`, lemma `doobup` and its proof, lines 2138–2198.
Thin endpoints over the accepted modules `UpcrossingSourceHoldings`,
`UpcrossingSourcePathwiseGain`, `UpcrossingComplementTransformExpectation`
and `UpcrossingSourceTheorem`, plus new proofs of:

* the exact pathwise identity
  `(H·Y)_n = ∑_{k=1}^{N_n} (Y_{T_k} - Y_{S_k}) + (Y_n - Y_{S_{N_n+1}}) 1_{S_{N_n+1} < n}`
  (for any process `Y`, with the holding `H` built from the actual times of `X`);
* `H_n ∈ {0,1}`, equal to `1` exactly when `S_k < n ≤ T_k` for some `k`;
* the event identity `{S_k < n ≤ T_k} = {S_k ≤ n-1} ∩ {T_k ≤ n-1}ᶜ ∈ ℱ_{n-1}`;
* the telescoping `Y_n - Y_0 = ((K+H)·Y)_n` and additivity of the transform.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProSto.Martingales

open Classical

/-! ### Elementary telescoping on intervals -/

theorem source_sum_Icc_le_telescope (y : ℕ → ℝ) (u : ℕ) :
    ∀ n, (∑ k ∈ Finset.Icc 1 n, if k ≤ u then y k - y (k - 1) else 0) =
      y (min u n) - y 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      by_cases h : n + 1 ≤ u
      · rw [ite_eq_left h, min_eq_right h, min_eq_right (by omega : n ≤ u)]
        simp
      · rw [ite_eq_right h, min_eq_left (by omega : u ≤ n + 1), min_eq_left (by omega : u ≤ n)]
        ring

theorem source_sum_Icc_interval_telescope (y : ℕ → ℝ) (s u n : ℕ) (hsu : s ≤ u) :
    (∑ k ∈ Finset.Icc 1 n, if s < k ∧ k ≤ u then y k - y (k - 1) else 0) =
      y (min u n) - y (min s n) := by
  have hpt : ∀ k, (if s < k ∧ k ≤ u then y k - y (k - 1) else 0) =
      (if k ≤ u then y k - y (k - 1) else 0) - (if k ≤ s then y k - y (k - 1) else 0) := by
    intro k
    by_cases h1 : k ≤ s
    · have h2 : k ≤ u := le_trans h1 hsu
      have h3 : ¬ (s < k ∧ k ≤ u) := fun h => (Nat.lt_irrefl _ (lt_of_lt_of_le h.1 h1))
      simp [h1, h2, h3]
    · by_cases h2 : k ≤ u
      · have h3 : s < k ∧ k ≤ u := ⟨by omega, h2⟩
        simp [h1, h2, h3]
      · have h3 : ¬ (s < k ∧ k ≤ u) := fun h => h2 h.2
        simp [h1, h2, h3]
  rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_sub_distrib,
    source_sum_Icc_le_telescope, source_sum_Icc_le_telescope]
  ring

/-! ### Facts on the recursive times -/

theorem source_state_high_spec (x : ℕ → ℝ) (a b : ℝ) (j t : ℕ)
    (h : (upcrossingFirstPassageState x a b (j + 1)).2 = some t) :
    ∃ s, (upcrossingFirstPassageState x a b (j + 1)).1 = some s ∧ s ≤ t ∧ b ≤ x t := by
  simp only [upcrossingFirstPassageState] at h ⊢
  revert h
  split
  · intro h; simp at h
  · rename_i s hs
    intro h
    exact ⟨s, hs, (firstIndexAfter_spec h).1, (firstIndexAfter_spec h).2⟩

theorem source_state_low_spec (x : ℕ → ℝ) (a b : ℝ) (j s : ℕ)
    (h : (upcrossingFirstPassageState x a b (j + 1)).1 = some s) : x s ≤ a := by
  simp only [upcrossingFirstPassageState] at h
  revert h
  split
  · intro h; simp at h
  · intro h; exact (firstIndexAfter_spec h).2

/-- Gain of one recursive interval `(S_{j+1}, T_{j+1}]` over increments `1..n`. -/
theorem source_holding_interval_gain (x z : ℕ → ℝ) (a b : ℝ) (n j : ℕ) :
    (∑ k ∈ Finset.Icc 1 n,
        if sourceUpcrossingHoldingEvent x a b j k then z k - z (k - 1) else 0) =
      match (upcrossingFirstPassageState x a b (j + 1)).1 with
      | none => 0
      | some s => z (min (match (upcrossingFirstPassageState x a b (j + 1)).2 with
          | none => max s n
          | some t => t) n) - z (min s n) := by
  cases hS : (upcrossingFirstPassageState x a b (j + 1)).1 with
  | none =>
      simp only
      apply Finset.sum_eq_zero
      intro k _
      simp [sourceUpcrossingHoldingEvent, hS]
  | some s =>
      simp only
      set u : ℕ := match (upcrossingFirstPassageState x a b (j + 1)).2 with
        | none => max s n
        | some t => t with hu
      have hsu : s ≤ u := by
        cases hT : (upcrossingFirstPassageState x a b (j + 1)).2 with
        | none => simp [hu, hT]
        | some t =>
            obtain ⟨s', hs', hst, -⟩ := source_state_high_spec x a b j t hT
            rw [hS] at hs'
            cases hs'
            simpa [hu, hT] using hst
      rw [← source_sum_Icc_interval_telescope z s u n hsu]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hiff : sourceUpcrossingHoldingEvent x a b j k ↔ s < k ∧ k ≤ u := by
        unfold sourceUpcrossingHoldingEvent
        rw [hS]
        cases hT : (upcrossingFirstPassageState x a b (j + 1)).2 with
        | none =>
            simp only [hu, hT]
            constructor
            · rintro ⟨s', hs', hlt, -⟩
              cases hs'
              exact ⟨hlt, le_trans hkn (le_max_right _ _)⟩
            · rintro ⟨hlt, -⟩
              exact ⟨s, rfl, hlt, trivial⟩
        | some t =>
            simp only [hu, hT]
            constructor
            · rintro ⟨s', hs', hlt, hkt⟩
              cases hs'
              exact ⟨hlt, hkt⟩
            · rintro ⟨hlt, hkt⟩
              exact ⟨s, rfl, hlt, hkt⟩
      simp only [hiff]

/-- Counting a downward closed bounded predicate on `range L`. -/
theorem source_count_downward_closed (P : ℕ → Prop)
    (hdown : ∀ i j, i ≤ j → P j → P i) :
    ∀ L, (∀ j, P j → j < L) →
      ∀ j, P j ↔ j < ∑ k ∈ Finset.range L, (if P k then 1 else 0) := by
  intro L
  induction L with
  | zero => intro hb j; simp only [Finset.range_zero, Finset.sum_empty]; exact ⟨fun h => absurd (hb j h) (by omega), fun h => absurd h (by omega)⟩
  | succ L ih =>
      intro hb j
      by_cases hL : P L
      · have hall : ∀ k ∈ Finset.range (L + 1), P k :=
          fun k hk => hdown k L (by simp at hk; omega) hL
        rw [Finset.sum_congr rfl (fun k hk => ite_eq_left (hall k hk))]
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        exact ⟨hb j, fun h => hdown j L (by omega) hL⟩
      · have hb' : ∀ j, P j → j < L := by
          intro j hj
          have := hb j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp this with h | h
          · exact h
          · exact absurd (h ▸ hj) hL
        rw [Finset.sum_range_succ, ite_eq_right hL, add_zero]
        exact ih hb' j

theorem source_completion_iff_lt_count (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) (n j : ℕ) :
    (∃ t, (upcrossingFirstPassageState x a b (j + 1)).2 = some t ∧ t ≤ n) ↔
      j < sourceUpcrossingsAt x a b n := by
  have hdown : ∀ i j, i ≤ j →
      (∃ t, (upcrossingFirstPassageState x a b (j + 1)).2 = some t ∧ t ≤ n) →
      (∃ t, (upcrossingFirstPassageState x a b (i + 1)).2 = some t ∧ t ≤ n) := by
    intro i j hij hj
    rw [← sourceT_le_nat_iff] at hj ⊢
    exact ((source_upcrossing_times_monotone x a b (by omega : i + 1 ≤ j + 1)).1).trans hj
  have hb : ∀ j, (∃ t, (upcrossingFirstPassageState x a b (j + 1)).2 = some t ∧ t ≤ n) →
      j < n + 1 := by
    intro j hj
    by_contra hc
    exact sourceUpcrossingsAt_no_omitted_completions x hab n j (by omega) hj
  unfold sourceUpcrossingsAt
  convert source_count_downward_closed _ hdown (n + 1) hb j

/-- Source lines 2172–2176: the exact pathwise identity
`(H·Y)_n = ∑_{k=1}^{N_n}(Y_{T_k}-Y_{S_k}) + (Y_n-Y_{S_{N_n+1}})1_{S_{N_n+1}<n}`.
Here `H` is the holding built from the actual recursive times of `X` for
`[a,b]`, and the identity holds for every process `Y` (Lean index `j` is the
source `k = j+1`; on the displayed completed crossings the times are finite). -/
theorem source_upcrossing_transform_identity
    {Ω : Type*} (X Y : ℕ → Ω → ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) (ω : Ω) :
    discreteTransform (sourceUpcrossingHolding X a b n) Y n ω =
      (∑ j ∈ Finset.range (sourceUpcrossingsAt (fun i => X i ω) a b n),
        (Y ((upcrossingFirstPassageState (fun i => X i ω) a b (j + 1)).2.getD 0) ω -
          Y ((upcrossingFirstPassageState (fun i => X i ω) a b (j + 1)).1.getD 0) ω)) +
      (match (upcrossingFirstPassageState (fun i => X i ω) a b
          (sourceUpcrossingsAt (fun i => X i ω) a b n + 1)).1 with
        | none => 0
        | some s => if s < n then Y n ω - Y s ω else 0) := by
  set x : ℕ → ℝ := fun i => X i ω with hx
  set z : ℕ → ℝ := fun i => Y i ω with hz
  set N := sourceUpcrossingsAt x a b n with hN
  let G : ℕ → ℝ := fun j => ∑ k ∈ Finset.Icc 1 n,
    if sourceUpcrossingHoldingEvent x a b j k then z k - z (k - 1) else 0
  -- Step 1: exchange the two sums.
  have hstep1 : discreteTransform (sourceUpcrossingHolding X a b n) Y n ω =
      ∑ j ∈ Finset.range (n + 1), G j := by
    unfold discreteTransform
    have hH : ∀ k ∈ Finset.Icc 1 n, sourceUpcrossingHolding X a b n k ω * (Y k ω - Y (k - 1) ω) =
        ∑ j ∈ Finset.range (n + 1),
          if sourceUpcrossingHoldingEvent x a b j k then z k - z (k - 1) else 0 := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      rw [sourceUpcrossingHolding_eq_source_intervals X a b ω n k (by omega) (by omega),
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp [hz]
    rw [Finset.sum_congr rfl hH, Finset.sum_comm]
  -- Step 2: vanishing of the intervals after the first unfinished one.
  have hnotP : ¬ ∃ t, (upcrossingFirstPassageState x a b (N + 1)).2 = some t ∧ t ≤ n := by
    rw [source_completion_iff_lt_count x hab n N]; exact lt_irrefl _
  have hTN : ¬ sourceT x a b (N + 1) ≤ (n : WithTop ℕ) := by
    rwa [sourceT_le_nat_iff]
  have hlate : ∀ j, N < j → G j = 0 := by
    intro j hj
    have hSj : sourceT x a b (N + 1) ≤ sourceS x a b (j + 1) :=
      (source_upcrossing_times_monotone x a b (by omega : N + 1 ≤ j)).2
    simp only [G]
    rw [source_holding_interval_gain]
    cases hS : (upcrossingFirstPassageState x a b (j + 1)).1 with
    | none => rfl
    | some s =>
        have hsn : n < s := by
          by_contra hc
          apply hTN
          refine hSj.trans ?_
          simp [sourceS, hS, sourceUpcrossingOptionTime]
          omega
        simp only
        have hu : n ≤ (match (upcrossingFirstPassageState x a b (j + 1)).2 with
            | none => max s n
            | some t => t) := by
          cases hT : (upcrossingFirstPassageState x a b (j + 1)).2 with
          | none => simp
          | some t =>
              obtain ⟨s', hs', hst, -⟩ := source_state_high_spec x a b j t hT
              rw [hS] at hs'; cases hs'
              simp only; omega
        rw [min_eq_right hu, min_eq_right (le_of_lt hsn), sub_self]
  have hlast : G (n + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    rw [ite_eq_right (sourceUpcrossingHolding_no_omitted_intervals x hab (n + 1) (n + 1) k
      le_rfl (by omega))]
  have hNle : N ≤ n + 1 := by
    have h := (source_completion_iff_lt_count x hab n)
    by_contra hc
    have hP := (h (n + 1)).2 (by omega)
    exact sourceUpcrossingsAt_no_omitted_completions x hab n (n + 1) le_rfl hP
  have hsplit : ∑ j ∈ Finset.range (n + 1), G j = ∑ j ∈ Finset.range N, G j + G N := by
    have h1 : ∑ j ∈ Finset.range (n + 1), G j = ∑ j ∈ Finset.range (n + 2), G j := by
      rw [Finset.sum_range_succ (n := n + 1), hlast, add_zero]
    rw [h1, ← Finset.sum_range_add_sum_Ico G (by omega : N + 1 ≤ n + 2),
      Finset.sum_range_succ]
    have h2 : ∑ j ∈ Finset.Ico (N + 1) (n + 2), G j = 0 :=
      Finset.sum_eq_zero fun j hj => hlate j (by simp at hj; omega)
    rw [h2, add_zero]
  -- Step 3: completed intervals and the unfinished one.
  have hdone : ∀ j ∈ Finset.range N, G j =
      z ((upcrossingFirstPassageState x a b (j + 1)).2.getD 0) -
        z ((upcrossingFirstPassageState x a b (j + 1)).1.getD 0) := by
    intro j hj
    obtain ⟨t, hT, htn⟩ := (source_completion_iff_lt_count x hab n j).2 (Finset.mem_range.mp hj)
    obtain ⟨s, hS, hst, -⟩ := source_state_high_spec x a b j t hT
    simp only [G]
    rw [source_holding_interval_gain]
    simp only [hS, hT, Option.getD_some]
    rw [min_eq_left htn, min_eq_left (hst.trans htn)]
  have hcur : G N =
      (match (upcrossingFirstPassageState x a b (N + 1)).1 with
        | none => 0
        | some s => if s < n then z n - z s else 0) := by
    simp only [G]
    rw [source_holding_interval_gain]
    cases hS : (upcrossingFirstPassageState x a b (N + 1)).1 with
    | none => rfl
    | some s =>
        simp only
        have hu : min (match (upcrossingFirstPassageState x a b (N + 1)).2 with
            | none => max s n
            | some t => t) n = n := by
          cases hT : (upcrossingFirstPassageState x a b (N + 1)).2 with
          | none => simp
          | some t =>
              have : n < t := by
                by_contra hc; exact hnotP ⟨t, hT, by omega⟩
              simp only; omega
        rw [hu]
        by_cases hsn : s < n
        · rw [ite_eq_left hsn, min_eq_left (le_of_lt hsn)]
        · rw [ite_eq_right hsn, min_eq_right (by omega), sub_self]
  rw [hstep1, hsplit, Finset.sum_congr rfl hdone, hcur]

/-- Source lines 2177–2179: `Y_{S_{N_n+1}} = 0` on `{S_{N_n+1} < ∞}` and
`Y_n ≥ 0` for `Y = (X-a)^+`, hence
`(H·Y)_n ≥ ∑_{k=1}^{N_n} (Y_{T_k} - Y_{S_k})`, each completed term being
at least `b-a`. -/
theorem source_upcrossing_transform_lower_bound
    {Ω : Type*} (X : ℕ → Ω → ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) (ω : Ω) :
    (∀ s, (upcrossingFirstPassageState (fun i => X i ω) a b
        (sourceUpcrossingsAt (fun i => X i ω) a b n + 1)).1 = some s →
        sourceUpcrossingPositivePart X a s ω = 0) ∧
    0 ≤ sourceUpcrossingPositivePart X a n ω ∧
    (∑ j ∈ Finset.range (sourceUpcrossingsAt (fun i => X i ω) a b n),
        (sourceUpcrossingPositivePart X a
            ((upcrossingFirstPassageState (fun i => X i ω) a b (j + 1)).2.getD 0) ω -
          sourceUpcrossingPositivePart X a
            ((upcrossingFirstPassageState (fun i => X i ω) a b (j + 1)).1.getD 0) ω)) ≤
      discreteTransform (sourceUpcrossingHolding X a b n) (sourceUpcrossingPositivePart X a) n ω ∧
    (∀ j ∈ Finset.range (sourceUpcrossingsAt (fun i => X i ω) a b n),
        b - a ≤ sourceUpcrossingPositivePart X a
            ((upcrossingFirstPassageState (fun i => X i ω) a b (j + 1)).2.getD 0) ω -
          sourceUpcrossingPositivePart X a
            ((upcrossingFirstPassageState (fun i => X i ω) a b (j + 1)).1.getD 0) ω) := by
  set x : ℕ → ℝ := fun i => X i ω
  have hzero : ∀ j s, (upcrossingFirstPassageState x a b (j + 1)).1 = some s →
      sourceUpcrossingPositivePart X a s ω = 0 := by
    intro j s hs
    have := source_state_low_spec x a b j s hs
    simp only [sourceUpcrossingPositivePart]
    exact posPart_eq_zero.mpr (by simp only [x] at this; linarith)
  refine ⟨fun s hs => hzero _ s hs, posPart_nonneg _, ?_, ?_⟩
  · rw [source_upcrossing_transform_identity X _ hab n ω]
    have hlastnn : 0 ≤ (match (upcrossingFirstPassageState x a b
          (sourceUpcrossingsAt x a b n + 1)).1 with
        | none => 0
        | some s => if s < n then sourceUpcrossingPositivePart X a n ω -
            sourceUpcrossingPositivePart X a s ω else (0 : ℝ)) := by
      cases hS : (upcrossingFirstPassageState x a b (sourceUpcrossingsAt x a b n + 1)).1 with
      | none => exact le_rfl
      | some s =>
          simp only
          split_ifs
          · rw [hzero _ s hS, sub_zero]; exact posPart_nonneg _
          · exact le_rfl
    linarith
  · intro j hj
    obtain ⟨t, hT, -⟩ := (source_completion_iff_lt_count x hab n j).2 (Finset.mem_range.mp hj)
    obtain ⟨s, hS, -, hbt⟩ := source_state_high_spec x a b j t hT
    simp only [x] at hT hS
    rw [hT, hS, Option.getD_some, Option.getD_some, hzero j s hS, sub_zero]
    simp only [sourceUpcrossingPositivePart]
    simp only [x] at hbt
    exact le_trans (by linarith) (le_posPart _)

/-! ### Holdings, predictability, transforms -/

/-- Source lines 2161–2169: `H_n = ∑_k 1_{S_k < n ≤ T_k}` takes only the values
`0,1`; it is `1` exactly when `n` lies between a descent and the next ascent
(`S_k < n ≤ T_k` for some `k`), and `K_n = 1 - H_n`. -/
theorem source_upcrossing_holding_values
    {Ω : Type*} (X : ℕ → Ω → ℝ) {a b : ℝ} (hab : a < b) (ω : Ω) (horizon k : ℕ)
    (hk0 : 0 < k) (hkN : k ≤ horizon + 1) :
    sourceUpcrossingHolding X a b horizon k ω =
      ∑' j : ℕ, (if sourceUpcrossingHoldingEvent (fun i => X i ω) a b j k then (1 : ℝ) else 0) ∧
    sourceUpcrossingHolding X a b horizon k ω =
      (if ∃ j, sourceUpcrossingHoldingEvent (fun i => X i ω) a b j k then 1 else 0) ∧
    (∀ j, sourceUpcrossingHoldingEvent (fun i => X i ω) a b j k ↔
      sourceS (fun i => X i ω) a b (j + 1) < (k : WithTop ℕ) ∧
        (k : WithTop ℕ) ≤ sourceT (fun i => X i ω) a b (j + 1)) := by
  set x : ℕ → ℝ := fun i => X i ω
  have hev : ∀ j, sourceUpcrossingHoldingEvent x a b j k ↔
      sourceS x a b (j + 1) < (k : WithTop ℕ) ∧ (k : WithTop ℕ) ≤ sourceT x a b (j + 1) := by
    intro j
    unfold sourceUpcrossingHoldingEvent sourceS sourceT
    cases hS : (upcrossingFirstPassageState x a b (j + 1)).1 with
    | none => simp [sourceUpcrossingOptionTime]
    | some s =>
        cases hT : (upcrossingFirstPassageState x a b (j + 1)).2 with
        | none => simp [sourceUpcrossingOptionTime]
        | some t => simp [sourceUpcrossingOptionTime]
  have hdisj : ∀ i j, sourceUpcrossingHoldingEvent x a b i k →
      sourceUpcrossingHoldingEvent x a b j k → i = j := by
    have hlt : ∀ i j, i < j → sourceUpcrossingHoldingEvent x a b i k →
        ¬ sourceUpcrossingHoldingEvent x a b j k := by
      intro i j hij hi hj
      rw [hev] at hi hj
      have hmono := (source_upcrossing_times_monotone x a b (by omega : i + 1 ≤ j)).2
      exact lt_irrefl _ ((hi.2.trans hmono).trans_lt hj.1)
    intro i j hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hj (hlt i j h hi)
    · exact h
    · exact absurd hi (hlt j i h hj)
  have htsum := sourceUpcrossingHolding_eq_indicator_tsum X hab ω horizon k hk0 hkN
  refine ⟨htsum, ?_, hev⟩
  rw [htsum]
  by_cases hex : ∃ j, sourceUpcrossingHoldingEvent x a b j k
  · obtain ⟨j, hj⟩ := hex
    rw [ite_eq_left ⟨j, hj⟩, tsum_eq_single j]
    · exact ite_eq_left hj
    · intro i hi
      rw [ite_eq_right]
      exact fun h => hi (hdisj i j h hj)
  · rw [ite_eq_right hex]
    exact (tsum_congr fun j => ite_eq_right fun h => hex ⟨j, h⟩).trans tsum_zero

/-- Source lines 2183–2188: `{S_k < n ≤ T_k} = {S_k ≤ n-1} ∩ {T_k ≤ n-1}ᶜ ∈ ℱ_{n-1}`
(for `n ≥ 1`); hence `H` is predictable and `K = 1 - H` is nonnegative and
predictable. -/
theorem source_upcrossing_holding_predictable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    {a b : ℝ} (hab : a < b) (horizon : ℕ) :
    (∀ j m : ℕ,
      {ω | sourceUpcrossingHoldingEvent (fun i => X i ω) a b j (m + 1)} =
        {ω | sourceS (fun i => X i ω) a b (j + 1) ≤ (m : WithTop ℕ)} ∩
          {ω | sourceT (fun i => X i ω) a b (j + 1) ≤ (m : WithTop ℕ)}ᶜ ∧
      MeasurableSet[ℱ m] {ω | sourceUpcrossingHoldingEvent (fun i => X i ω) a b j (m + 1)}) ∧
    IsStronglyPredictable ℱ (sourceUpcrossingHolding X a b horizon) ∧
    IsStronglyPredictable ℱ (fun k ω => 1 - sourceUpcrossingHolding X a b horizon k ω) ∧
    (∀ k ω, 0 ≤ 1 - sourceUpcrossingHolding X a b horizon k ω ∧
      1 - sourceUpcrossingHolding X a b horizon k ω ≤ 1) := by
  have hH := sourceUpcrossingHolding_predictable ℱ X hX a b horizon
  refine ⟨?_, hH, ?_, ?_⟩
  · intro j m
    have hset : {ω | sourceUpcrossingHoldingEvent (fun i => X i ω) a b j (m + 1)} =
        {ω | sourceS (fun i => X i ω) a b (j + 1) ≤ (m : WithTop ℕ)} ∩
          {ω | sourceT (fun i => X i ω) a b (j + 1) ≤ (m : WithTop ℕ)}ᶜ := by
      ext ω
      have h := (source_upcrossing_holding_values X hab ω (m + 1) (m + 1) (by omega)
        (by omega)).2.2 j
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
      rw [h]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · cases hS : sourceS (fun i => X i ω) a b (j + 1) with
          | top => rw [hS] at h1; exact absurd h1 (not_lt.mpr le_top)
          | coe s =>
              rw [hS] at h1
              have : s < m + 1 := WithTop.coe_lt_coe.mp h1
              exact WithTop.coe_le_coe.mpr (by omega : s ≤ m)
        · intro h3
          have := h2.trans h3
          have : m + 1 ≤ m := WithTop.coe_le_coe.mp this
          omega
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · cases hS : sourceS (fun i => X i ω) a b (j + 1) with
          | top => rw [hS] at h1; exact absurd h1 (not_le.mpr (WithTop.coe_lt_top m))
          | coe s =>
              rw [hS] at h1
              have : s ≤ m := WithTop.coe_le_coe.mp h1
              exact WithTop.coe_lt_coe.mpr (by omega : s < m + 1)
        · cases hT : sourceT (fun i => X i ω) a b (j + 1) with
          | top => exact le_top
          | coe t =>
              rw [hT] at h2
              have : ¬ t ≤ m := fun h => h2 (WithTop.coe_le_coe.mpr h)
              exact WithTop.coe_le_coe.mpr (by omega : m + 1 ≤ t)
    refine ⟨hset, ?_⟩
    rw [hset]
    have hS := (source_upcrossing_adaptation ℱ X hX hab).2.1 j
    have hT := (source_upcrossing_adaptation ℱ X hX hab).1 (j + 1)
    exact (hS m).inter (hT m).compl
  · apply IsStronglyPredictable.iff_measurable_add_one.mpr
    refine ⟨?_, ?_⟩
    · simpa [sourceUpcrossingHolding] using
        (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω => (1 : ℝ)))
    · intro k
      exact stronglyMeasurable_const.sub (hH.measurable_add_one k)
  · intro k ω
    have h := sourceUpcrossingHolding_range X a b horizon k ω
    constructor <;> linarith [h.1, h.2]

/-- Source lines 2156–2159 and 2170–2171: telescoping
`Y_n - Y_0 = ∑_{k=1}^n (Y_k - Y_{k-1}) = ∑_{k=1}^n (H_k+K_k)(Y_k-Y_{k-1}) = ((K+H)·Y)_n`
with `K = 1 - H`, and `(H+K)·Y = H·Y + K·Y`. -/
theorem source_upcrossing_transform_telescoping
    {Ω : Type*} (H Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Y n ω - Y 0 ω = ∑ k ∈ Finset.Icc 1 n, (Y k ω - Y (k - 1) ω) ∧
    ∑ k ∈ Finset.Icc 1 n, (Y k ω - Y (k - 1) ω) =
      ∑ k ∈ Finset.Icc 1 n, (H k ω + (1 - H k ω)) * (Y k ω - Y (k - 1) ω) ∧
    ∑ k ∈ Finset.Icc 1 n, (H k ω + (1 - H k ω)) * (Y k ω - Y (k - 1) ω) =
      discreteTransform (fun k ω => (1 - H k ω) + H k ω) Y n ω ∧
    discreteTransform (fun k ω => H k ω + (1 - H k ω)) Y n ω =
      discreteTransform H Y n ω + discreteTransform (fun k ω => 1 - H k ω) Y n ω := by
  have htel : Y n ω - Y 0 ω = ∑ k ∈ Finset.Icc 1 n, (Y k ω - Y (k - 1) ω) := by
    have := source_sum_Icc_le_telescope (fun k => Y k ω) n n
    simp only [le_refl, min_self] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k hk => by
      rw [ite_eq_left (Finset.mem_Icc.mp hk).2]
  refine ⟨htel, ?_, ?_, ?_⟩
  · exact Finset.sum_congr rfl fun k _ => by ring
  · unfold discreteTransform
    exact Finset.sum_congr rfl fun k _ => by ring
  · unfold discreteTransform
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring

/-! ### Expectations -/

/-- Source lines 2150–2151: `Y = (X-a)^+` is a submartingale. -/
theorem source_upcrossing_positivePart_submartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ) (a : ℝ) :
    Submartingale (fun n ω => (X n ω - a)⁺) ℱ μ :=
  sourceUpcrossing_positivePart_submartingale μ ℱ X hX a

/-- Source lines 2180–2198: `E((H·Y)_n) ≥ (b-a) E(N_n)`;
`K·Y` is a submartingale with `E((K·Y)_n) ≥ E((K·Y)_0) = 0`; and the final chain
`(b-a)E(N_n) ≤ E((H·Y)_n) ≤ E((H·Y)_n + (K·Y)_n) = E(Y_n - Y_0)`. -/
theorem source_upcrossing_expectation_chain
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    {a b : ℝ} (hab : a < b) (n : ℕ) :
    let H := sourceUpcrossingHolding X a b n
    let K : ℕ → Ω → ℝ := fun k ω => 1 - H k ω
    let Y := sourceUpcrossingPositivePart X a
    Submartingale (discreteTransform K Y) ℱ μ ∧
    (∫ ω, discreteTransform K Y 0 ω ∂μ) = 0 ∧
    0 ≤ ∫ ω, discreteTransform K Y n ω ∂μ ∧
    (b - a) * (∫ ω, (sourceUpcrossingsAt (fun i => X i ω) a b n : ℝ) ∂μ) ≤
      ∫ ω, discreteTransform H Y n ω ∂μ ∧
    (∫ ω, discreteTransform H Y n ω ∂μ) ≤
      ∫ ω, (discreteTransform H Y n ω + discreteTransform K Y n ω) ∂μ ∧
    (∫ ω, (discreteTransform H Y n ω + discreteTransform K Y n ω) ∂μ) =
      ∫ ω, (Y n ω - Y 0 ω) ∂μ := by
  intro H K Y
  have hY := sourceUpcrossing_positivePart_submartingale μ ℱ X hX a
  have hP := source_upcrossing_holding_predictable ℱ X hX.stronglyAdapted hab n
  have hHRange (k : ℕ) (ω : Ω) : 0 ≤ H k ω ∧ H k ω ≤ 1 :=
    sourceUpcrossingHolding_range X a b n k ω
  have hHBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ω, ‖H k ω‖ ≤ C :=
    ⟨1, by norm_num, fun k ω => by rw [Real.norm_of_nonneg (hHRange k ω).1]; exact (hHRange k ω).2⟩
  have hKBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ω, ‖K k ω‖ ≤ C :=
    ⟨1, by norm_num, fun k ω => by
      rw [Real.norm_of_nonneg (hP.2.2.2 k ω).1]; exact (hP.2.2.2 k ω).2⟩
  have hHSub := (predictableTransform_source_lemma μ ℱ H Y).2.2.2 hP.2.1 hHBound
    (fun k ω => (hHRange k ω).1) hY
  have hKSub := (predictableTransform_source_lemma μ ℱ K Y).2.2.2 hP.2.2.1 hKBound
    (fun k ω => (hP.2.2.2 k ω).1) hY
  have hK0 : (∫ ω, discreteTransform K Y 0 ω ∂μ) = 0 := by
    simp [discreteTransform]
  have hKn := predictable_unit_interval_transform_integral_nonneg ℱ K Y hP.2.2.1 hP.2.2.2 hY n
  have hCountInt := sourceUpcrossingsAt_integrable μ ℱ X hX.stronglyAdapted hab n
  have hGain : (b - a) * (∫ ω, (sourceUpcrossingsAt (fun i => X i ω) a b n : ℝ) ∂μ) ≤
      ∫ ω, discreteTransform H Y n ω ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hCountInt.const_mul _) (hHSub.integrable n)
      (Filter.Eventually.of_forall fun ω => sourceUpcrossing_pathwise_gain X hab n ω)
  have hAdd : (∫ ω, (discreteTransform H Y n ω + discreteTransform K Y n ω) ∂μ) =
      (∫ ω, discreteTransform H Y n ω ∂μ) + ∫ ω, discreteTransform K Y n ω ∂μ :=
    integral_add (hHSub.integrable n) (hKSub.integrable n)
  refine ⟨hKSub, hK0, hKn, hGain, by linarith, ?_⟩
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    sourceUpcrossing_complementary_gains_sum H Y n ω)

/-- Source lines 2139–2144, lemma `doobup`: for a submartingale, all `a<b` and
all `n`, `(b-a) E(N_n([a,b],X)) ≤ E((X_n-a)^+ - (X_0-a)^+)`. -/
theorem source_doob_upcrossing_inequality
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : Submartingale X ℱ μ)
    (a b : ℝ) (hab : a < b) (n : ℕ) :
    (b - a) * (∫ ω, (sourceUpcrossingsAt (fun i => X i ω) a b n : ℝ) ∂μ) ≤
      ∫ ω, (X n ω - a)⁺ - (X 0 ω - a)⁺ ∂μ :=
  doobUpcrossing_full_source_inequality μ ℱ X hX a b hab n

end ProSto.Martingales
