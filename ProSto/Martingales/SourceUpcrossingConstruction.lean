import ProSto.Martingales.UpcrossingMondesCriterion
import ProSto.Martingales.UpcrossingSourcePathwiseGain
import ProSto.Martingales.SourceMonotoneMaximumAndCrossings

/-!
# Source upcrossing construction, criterion `mondes`, and adaptation

Source: `ch-martingales.tex`, lines 2076–2135. The recursive source times
`S_k(x), T_k(x)` are `upcrossingFirstPassageState` (with `none = +∞`), read in
`ℕ ∪ {+∞}` through `sourceUpcrossingOptionTime`. This module states the source
claims about this construction as thin endpoints over the accepted upcrossing
modules, and adds:

* the interlacing `T_k ≤ S_{k+1} ≤ T_{k+1}` for every `k ≥ 0`;
* the fact that `N_n([a,b],x)` only depends on `x_0, …, x_n`;
* the source's bounded union formula for `{T_k(X) ≤ n}` and its
  `ℱ_n`-measurability, plus `ℱ_n`-measurability of `N_n([a,b],X)`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProSto.Martingales

open Classical

/-- `T_k(x)` in `ℕ ∪ {+∞}` (source lines 2076–2086). -/
noncomputable def sourceT (x : ℕ → ℝ) (a b : ℝ) (k : ℕ) : WithTop ℕ :=
  sourceUpcrossingOptionTime (upcrossingFirstPassageState x a b k).2

/-- `S_k(x)` in `ℕ ∪ {+∞}` for `k ≥ 1` (source lines 2076–2086). -/
noncomputable def sourceS (x : ℕ → ℝ) (a b : ℝ) (k : ℕ) : WithTop ℕ :=
  sourceUpcrossingOptionTime (upcrossingFirstPassageState x a b k).1

theorem sourceUpcrossingOptionTime_firstIndexAfter_ge
    (p : ℕ → Prop) (start : ℕ) :
    (start : WithTop ℕ) ≤ sourceUpcrossingOptionTime (firstIndexAfter p start) := by
  cases h : firstIndexAfter p start with
  | none => simp [sourceUpcrossingOptionTime]
  | some m =>
      simpa [sourceUpcrossingOptionTime] using (firstIndexAfter_spec h).1

/-- Source lines 2076–2086: the recursion `T₀ = 0`,
`S_{k+1} = inf{n ≥ T_k : x_n ≤ a}`, `T_{k+1} = inf{n ≥ S_{k+1} : x_n ≥ b}`,
with `inf ∅ = +∞` (an infinite previous time propagates `+∞`). -/
theorem source_upcrossing_recursion (x : ℕ → ℝ) (a b : ℝ) (k : ℕ) :
    sourceT x a b 0 = 0 ∧
    (upcrossingFirstPassageState x a b (k + 1)).1 =
      (match (upcrossingFirstPassageState x a b k).2 with
        | none => none
        | some t => firstIndexAfter (fun n => x n ≤ a) t) ∧
    (upcrossingFirstPassageState x a b (k + 1)).2 =
      (match (upcrossingFirstPassageState x a b (k + 1)).1 with
        | none => none
        | some s => firstIndexAfter (fun n => b ≤ x n) s) ∧
    (∀ start n, firstIndexAfter (fun m => x m ≤ a) start = some n ↔
      (start ≤ n ∧ x n ≤ a ∧ ∀ m, start ≤ m → x m ≤ a → n ≤ m)) ∧
    (∀ start, firstIndexAfter (fun m => x m ≤ a) start = none ↔
      ¬ ∃ m, start ≤ m ∧ x m ≤ a) ∧
    (∀ start n, firstIndexAfter (fun m => b ≤ x m) start = some n ↔
      (start ≤ n ∧ b ≤ x n ∧ ∀ m, start ≤ m → b ≤ x m → n ≤ m)) ∧
    (∀ start, firstIndexAfter (fun m => b ≤ x m) start = none ↔
      ¬ ∃ m, start ≤ m ∧ b ≤ x m) := by
  have hsome : ∀ (p : ℕ → Prop) start n, firstIndexAfter p start = some n ↔
      (start ≤ n ∧ p n ∧ ∀ m, start ≤ m → p m → n ≤ m) := by
    intro p start n
    constructor
    · intro h
      exact ⟨(firstIndexAfter_spec h).1, (firstIndexAfter_spec h).2,
        fun m hm hpm => firstIndexAfter_min h hm hpm⟩
    · rintro ⟨hs, hp, hmin⟩
      have hex : ∃ n, start ≤ n ∧ p n := ⟨n, hs, hp⟩
      have hfind : Nat.find hex = n := by
        apply le_antisymm
        · exact Nat.find_min' hex ⟨hs, hp⟩
        · exact hmin _ (Nat.find_spec hex).1 (Nat.find_spec hex).2
      simp [firstIndexAfter, hex, hfind]
  have hnone : ∀ (p : ℕ → Prop) start, firstIndexAfter p start = none ↔
      ¬ ∃ m, start ≤ m ∧ p m := by
    intro p start
    unfold firstIndexAfter
    split <;> simp_all
  refine ⟨rfl, rfl, rfl, fun s n => hsome _ s n, fun s => hnone _ s,
    fun s n => hsome _ s n, fun s => hnone _ s⟩

/-- Source line 2087: `T_k(x) ≤ S_{k+1}(x) ≤ T_{k+1}(x)` for every `k ≥ 0`,
in `ℕ ∪ {+∞}`. -/
theorem source_upcrossing_times_interlace (x : ℕ → ℝ) (a b : ℝ) (k : ℕ) :
    sourceT x a b k ≤ sourceS x a b (k + 1) ∧
      sourceS x a b (k + 1) ≤ sourceT x a b (k + 1) := by
  unfold sourceT sourceS
  simp only [upcrossingFirstPassageState]
  cases hk : (upcrossingFirstPassageState x a b k).2 with
  | none => simp [sourceUpcrossingOptionTime]
  | some start =>
      simp only
      refine ⟨sourceUpcrossingOptionTime_firstIndexAfter_ge _ start, ?_⟩
      cases hs : firstIndexAfter (fun n => x n ≤ a) start with
      | none => simp [sourceUpcrossingOptionTime]
      | some m =>
          exact sourceUpcrossingOptionTime_firstIndexAfter_ge
            (fun n => b ≤ x n) m

/-- The times are nondecreasing in `k`: `T_j ≤ T_k` and `T_j ≤ S_{k+1}` for `j ≤ k`. -/
theorem source_upcrossing_times_monotone (x : ℕ → ℝ) (a b : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    sourceT x a b j ≤ sourceT x a b k ∧ sourceT x a b j ≤ sourceS x a b (k + 1) := by
  induction hjk with
  | refl => exact ⟨le_rfl, (source_upcrossing_times_interlace x a b j).1⟩
  | step _ ih =>
      rename_i m _
      have h := source_upcrossing_times_interlace x a b m
      have h' := source_upcrossing_times_interlace x a b (m + 1)
      exact ⟨ih.2.trans h.2, (ih.2.trans h.2).trans h'.1⟩

theorem sourceT_le_nat_iff (x : ℕ → ℝ) (a b : ℝ) (k n : ℕ) :
    sourceT x a b k ≤ (n : WithTop ℕ) ↔
      ∃ t, (upcrossingFirstPassageState x a b k).2 = some t ∧ t ≤ n := by
  unfold sourceT
  cases (upcrossingFirstPassageState x a b k).2 <;>
    simp [sourceUpcrossingOptionTime]

theorem sourceT_lt_top_iff (x : ℕ → ℝ) (a b : ℝ) (k : ℕ) :
    sourceT x a b k < ⊤ ↔ ∃ t, (upcrossingFirstPassageState x a b k).2 = some t := by
  unfold sourceT
  cases (upcrossingFirstPassageState x a b k).2 <;>
    simp [sourceUpcrossingOptionTime]

/-- Source lines 2088–2092: `N_n = ∑_{k≥1} 1_{T_k ≤ n}` and
`N_∞ = ∑_{k≥1} 1_{T_k < ∞}` (Lean index `k` is the source `k+1`). -/
theorem source_upcrossing_counts_def (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    (sourceUpcrossingsAt x a b n : ℝ≥0∞) =
      ∑' k : ℕ, (if sourceT x a b (k + 1) ≤ (n : WithTop ℕ) then (1 : ℝ≥0∞) else 0) ∧
    sourceUpcrossingCount x a b =
      ∑' k : ℕ, (if sourceT x a b (k + 1) < ⊤ then (1 : ℝ≥0∞) else 0) := by
  constructor
  · rw [sourceUpcrossingsAt_eq_indicator_tsum x hab n]
    simp only [sourceT_le_nat_iff]
  · unfold sourceUpcrossingCount
    refine tsum_congr fun k => ?_
    have h := sourceT_lt_top_iff x a b (k + 1)
    by_cases hk : k ∈ upcrossingCompletionIndices x a b
    · have : sourceT x a b (k + 1) < ⊤ := h.2 hk
      simp [hk, this]
    · have : ¬ sourceT x a b (k + 1) < ⊤ := fun h' => hk (h.1 h')
      simp only [hk, this, ite_false]

/-- `N_n` only depends on the terms `x_0, …, x_n`. -/
theorem sourceUpcrossingsAt_eq_of_prefix (x y : ℕ → ℝ) {a b : ℝ} (hab : a < b) (n : ℕ)
    (h : ∀ i, i ≤ n → x i = y i) :
    sourceUpcrossingsAt x a b n = sourceUpcrossingsAt y a b n := by
  have hx := sourceUpcrossingsAt_eq_bounded_count (fun i (_ : Unit) => x i) hab () n
  have hy := sourceUpcrossingsAt_eq_bounded_count (fun i (_ : Unit) => y i) hab () n
  rw [hx, hy]
  unfold upcrossingsBefore
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  rw [(sourceCrossings_eq_of_prefix (fun i (_ : Unit) => x i) (fun i (_ : Unit) => y i)
    a b () (n + 1) k (fun i hi => h i (Nat.lt_succ_iff.mp hi))).1]

/-- Source lines 2093–2095: `N_n([a,b],x)` is the number of upcrossings of
`[a,b]` made by `x_0, …, x_n`: it only depends on this prefix, and it equals
the classical count of completed crossings strictly before `n+1`. -/
theorem source_upcrossing_count_finite_horizon (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    (∀ y : ℕ → ℝ, (∀ i, i ≤ n → x i = y i) →
      sourceUpcrossingsAt x a b n = sourceUpcrossingsAt y a b n) ∧
    sourceUpcrossingsAt x a b n = upcrossingsBefore a b (fun i (_ : Unit) => x i) (n + 1) () := by
  exact ⟨fun y h => sourceUpcrossingsAt_eq_of_prefix x y hab n h,
    sourceUpcrossingsAt_eq_bounded_count (fun i (_ : Unit) => x i) hab () n⟩

/-- Source lines 2096–2097: `N_∞([a,b],x)` is the number of upcrossings of the
whole sequence: the supremum of the finite-horizon counts, equivalently the
extended cardinality of the set of completed crossings. -/
theorem source_upcrossing_count_whole_sequence (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) :
    (⨆ n, (sourceUpcrossingsAt x a b n : ℝ≥0∞)) = sourceUpcrossingCount x a b ∧
    sourceUpcrossingCount x a b = (upcrossingCompletionIndices x a b).encard :=
  ⟨source_upcrossing_count_iSup x a b hab, sourceUpcrossingCount_eq_encard x a b⟩

/-- Source lines 2100–2102, lemma `mondes`. -/
theorem source_mondes (x : ℕ → ℝ) :
    (∃ l : EReal, Tendsto (fun n => (x n : EReal)) atTop (𝓝 l)) ↔
      ∀ a b : ℚ, a < b → sourceUpcrossingCount x (a : ℝ) (b : ℝ) < ⊤ :=
  mondes_upcrossing_criterion x

/-- Source lines 2106–2112 (direct part of the proof of `mondes`): for a limit
in `ℝ`, `+∞` or `-∞`, from some rank no low visit is followed by a high visit,
and the number of upcrossings is finite (for all real `a<b`). -/
theorem source_mondes_direct (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) {l : EReal}
    (hlim : Tendsto (fun n => (x n : EReal)) atTop (𝓝 l)) :
    (∃ N, ∀ i j, N ≤ i → i < j → ¬ (x i ≤ a ∧ b ≤ x j)) ∧
      sourceUpcrossingCount x a b < ⊤ :=
  ⟨exists_no_tail_pair_of_tendsto_ereal x hab hlim,
    sourceUpcrossingCount_lt_top_of_tendsto x hab hlim⟩

/-- Source lines 2114–2120 (converse part of the proof of `mondes`): if the
sequence does not converge in `[-∞,+∞]`, then `liminf < limsup`, there are
rationals `liminf < a < b < limsup`, infinitely many terms `< a`, infinitely
many terms `> b`, and infinitely many upcrossings of `[a,b]`. -/
theorem source_mondes_converse (x : ℕ → ℝ)
    (h : ¬ ∃ l : EReal, Tendsto (fun n => (x n : EReal)) atTop (𝓝 l)) :
    Filter.liminf (fun n => (x n : EReal)) atTop <
      Filter.limsup (fun n => (x n : EReal)) atTop ∧
    ∃ a b : ℚ,
      Filter.liminf (fun n => (x n : EReal)) atTop < ((a : ℝ) : EReal) ∧
      a < b ∧
      ((b : ℝ) : EReal) < Filter.limsup (fun n => (x n : EReal)) atTop ∧
      {n : ℕ | x n < a}.Infinite ∧ {n : ℕ | (b : ℝ) < x n}.Infinite ∧
      sourceUpcrossingCount x (a : ℝ) (b : ℝ) = ⊤ := by
  refine ⟨nonconvergent_ereal_sequence_has_strict_liminf_limsup x h, ?_⟩
  obtain ⟨a, b, hlow, hab, hhigh⟩ := exists_rational_thresholds_between_liminf_limsup x h
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have habQ : a < b := by exact_mod_cast habR
  refine ⟨a, b, hlow, habQ, hhigh, infinite_strict_low_visits_of_liminf_lt x hlow,
    infinite_strict_high_visits_of_lt_limsup x hhigh, ?_⟩
  have hchains := arbitrarily_many_source_upcrossing_chains_of_liminf_lt_limsup
    x habR hlow hhigh
  exact (sourceUpcrossingCount_eq_top_iff_arbitrarily_many_chains x habR).2
    (fun n => hchains (n + 1) 0)

/-! ### The bounded union formula for `{T_k ≤ n}` -/

/-- `k` ordered pairs `start ≤ m₁ < n₁ < m₂ < ⋯ < m_k < n_k ≤ n` with
`x_{m_i} ≤ a` and `x_{n_i} ≥ b`. -/
def SourceBoundedUpcrossingChain (x : ℕ → ℝ) (a b : ℝ) (n : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | k + 1, start =>
      ∃ i j : ℕ, start ≤ i ∧ i < j ∧ j ≤ n ∧ x i ≤ a ∧ b ≤ x j ∧
        SourceBoundedUpcrossingChain x a b n k (j + 1)

private noncomputable def sourceFreezeAfter (x : ℕ → ℝ) (a b : ℝ) (n : ℕ) : ℕ → ℝ :=
  fun i => if i ≤ n then x i else (a + b) / 2

private theorem chain_freeze_iff (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∀ k start, HasUpcrossingChain (sourceFreezeAfter x a b n) a b k start ↔
      SourceBoundedUpcrossingChain x a b n k start := by
  intro k
  induction k with
  | zero => intro start; simp [HasUpcrossingChain, SourceBoundedUpcrossingChain]
  | succ k ih =>
      intro start
      simp only [HasUpcrossingChain, SourceBoundedUpcrossingChain, ih]
      constructor
      · rintro ⟨i, j, hs, hij, hi, hj, ht⟩
        have hjn : j ≤ n := by
          by_contra hc
          simp only [sourceFreezeAfter, ite_eq_right hc] at hj
          linarith
        have hin : i ≤ n := by omega
        simp only [sourceFreezeAfter, ite_eq_left hin, ite_eq_left hjn] at hi hj
        exact ⟨i, j, hs, hij, hjn, hi, hj, ht⟩
      · rintro ⟨i, j, hs, hij, hjn, hi, hj, ht⟩
        have hin : i ≤ n := by omega
        refine ⟨i, j, hs, hij, ?_, ?_, ht⟩
        · simpa [sourceFreezeAfter, ite_eq_left hin] using hi
        · simpa [sourceFreezeAfter, ite_eq_left hjn] using hj

private theorem sourceT_le_iff_clip (x : ℕ → ℝ) (a b : ℝ) (n k : ℕ) :
    (∃ t, (upcrossingFirstPassageState x a b k).2 = some t ∧ t ≤ n) ↔
      upperCrossingTime a b (fun i (_ : Unit) => x i) (n + 1) k () < n + 1 := by
  rw [← sourceCrossing_high_clip_eq (fun i (_ : Unit) => x i) a b () (n + 1) k]
  cases (upcrossingFirstPassageState x a b k).2 <;>
    simp [sourceCrossingClip]

private theorem freeze_finite_le (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) (n k t : ℕ)
    (h : (upcrossingFirstPassageState (sourceFreezeAfter x a b n) a b k).2 = some t) :
    t ≤ n := by
  cases k with
  | zero =>
      simp [upcrossingFirstPassageState] at h
      omega
  | succ k =>
      simp only [upcrossingFirstPassageState] at h
      split at h
      · simp at h
      · rename_i m _
        have hb := (firstIndexAfter_spec h).2
        by_contra hc
        simp only [sourceFreezeAfter, ite_eq_right hc] at hb
        linarith

/-- Source lines 2130–2135: `{T_k ≤ n}` is the union over
`0 ≤ m₁ < n₁ < ⋯ < m_k < n_k ≤ n` of
`{x_{m₁} ≤ a, x_{n₁} ≥ b, …, x_{m_k} ≤ a, x_{n_k} ≥ b}` (pathwise form). -/
theorem source_sourceT_le_iff_bounded_chain (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) (n k : ℕ) :
    sourceT x a b k ≤ (n : WithTop ℕ) ↔ SourceBoundedUpcrossingChain x a b n k 0 := by
  let y := sourceFreezeAfter x a b n
  rw [sourceT_le_nat_iff, sourceT_le_iff_clip]
  have hpre : upperCrossingTime a b (fun i (_ : Unit) => x i) (n + 1) k () =
      upperCrossingTime a b (fun i (_ : Unit) => y i) (n + 1) k () :=
    (sourceCrossings_eq_of_prefix (fun i (_ : Unit) => x i) (fun i (_ : Unit) => y i)
      a b () (n + 1) k (fun i hi => by
        simp [y, sourceFreezeAfter, Nat.le_of_lt_succ hi])).1
  rw [hpre, ← sourceT_le_iff_clip y a b n k, ← chain_freeze_iff x hab n k 0,
    ← source_completion_iff_chain y hab k 0, upcrossingStateFrom_zero_eq_source]
  constructor
  · rintro ⟨t, ht, -⟩; exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩; exact ⟨t, ht, freeze_finite_le x hab n k t ht⟩

/-- The bounded chain event only involves `X_0, …, X_n`, hence lies in `ℱ_n`. -/
theorem measurableSet_bounded_chain
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (a b : ℝ) (n : ℕ) :
    ∀ k start, MeasurableSet[ℱ n]
      {ω | SourceBoundedUpcrossingChain (fun i => X i ω) a b n k start} := by
  intro k
  induction k with
  | zero => intro start; simp [SourceBoundedUpcrossingChain]
  | succ k ih =>
      intro start
      have hset : {ω | SourceBoundedUpcrossingChain (fun i => X i ω) a b n (k + 1) start} =
          ⋃ i : ℕ, ⋃ j : ℕ, ⋃ (_ : start ≤ i ∧ i < j ∧ j ≤ n),
            ({ω | X i ω ≤ a} ∩ {ω | b ≤ X j ω}) ∩
              {ω | SourceBoundedUpcrossingChain (fun i => X i ω) a b n k (j + 1)} := by
        ext ω
        simp only [SourceBoundedUpcrossingChain, Set.mem_ofPred_eq, Set.mem_iUnion,
          Set.mem_inter_iff, exists_prop]
        constructor
        · rintro ⟨i, j, h1, h2, h3, h4, h5, h6⟩; exact ⟨i, j, ⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩
        · rintro ⟨i, j, ⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩; exact ⟨i, j, h1, h2, h3, h4, h5, h6⟩
      rw [hset]
      refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
        MeasurableSet.iUnion fun hij => ?_
      have hi : Measurable[ℱ n] (X i) :=
        ((hX i).mono (ℱ.mono (by omega : i ≤ n))).measurable
      have hj : Measurable[ℱ n] (X j) :=
        ((hX j).mono (ℱ.mono hij.2.2)).measurable
      exact ((measurableSet_le hi measurable_const).inter
        (measurableSet_le measurable_const hj)).inter (ih (j + 1))

/-- Source lines 2130–2135: the union formula for `{T_k(X) ≤ n}` and its
membership in `ℱ_n`. -/
theorem source_sourceT_event_union_formula
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    {a b : ℝ} (hab : a < b) (k n : ℕ) :
    {ω | sourceT (fun i => X i ω) a b k ≤ (n : WithTop ℕ)} =
      {ω | SourceBoundedUpcrossingChain (fun i => X i ω) a b n k 0} ∧
    MeasurableSet[ℱ n] {ω | sourceT (fun i => X i ω) a b k ≤ (n : WithTop ℕ)} := by
  have heq : {ω | sourceT (fun i => X i ω) a b k ≤ (n : WithTop ℕ)} =
      {ω | SourceBoundedUpcrossingChain (fun i => X i ω) a b n k 0} := by
    ext ω
    exact source_sourceT_le_iff_bounded_chain (fun i => X i ω) hab n k
  exact ⟨heq, heq ▸ measurableSet_bounded_chain ℱ X hX a b n k 0⟩

/-- Source lines 2124–2136: for an adapted process, every `S_k(X)` and `T_k(X)`
is a stopping time, and `N_n([a,b],X)` is `ℱ_n`-measurable. -/
theorem source_upcrossing_adaptation
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    {a b : ℝ} (hab : a < b) :
    (∀ k, IsStoppingTime ℱ (fun ω => sourceT (fun i => X i ω) a b k)) ∧
    (∀ k, IsStoppingTime ℱ (fun ω => sourceS (fun i => X i ω) a b (k + 1))) ∧
    (∀ n, Measurable[ℱ n] (fun ω => sourceUpcrossingsAt (fun i => X i ω) a b n)) := by
  refine ⟨fun k => (sourceUpcrossing_passage_stopping_times ℱ X hX a b k).1,
    fun k => (sourceUpcrossing_passage_stopping_times ℱ X hX a b k).2, ?_⟩
  intro n
  have hev : ∀ k, MeasurableSet[ℱ n] {ω | ∃ t,
      (upcrossingFirstPassageState (fun i => X i ω) a b (k + 1)).2 = some t ∧ t ≤ n} := by
    intro k
    have h := (source_sourceT_event_union_formula ℱ X hX hab (k + 1) n).2
    simpa only [sourceT_le_nat_iff] using h
  unfold sourceUpcrossingsAt
  refine Finset.measurable_sum _ fun k _ => ?_
  exact Measurable.ite (hev k) measurable_const measurable_const

end ProSto.Martingales
