import ProSto.Martingales.UpcrossingSourceCount

/-!
# Recursive upcrossings and ordered visit chains

Source: ch-martingales.tex, recursive S_k,T_k and N∞, lines 2076–2097,
and the finite-chain extraction in mondes, lines 2118–2120. The parameterized
first-passage state below is the same recursion as upcrossingFirstPassageState,
with an arbitrary starting index, needed to apply induction to the suffix after
a completed crossing. We prove both directions between a finite source
completion and the source's ordered weak-inequality chain. The infinite-support
consequence is then an exact bridge between N∞ and arbitrarily many chains.
-/

namespace ProSto.Martingales

open Classical

/-- The source first-passage recursion started at an arbitrary finite index.
The first coordinate at zero is unused; the second coordinate is T₀=start.
none represents +∞. -/
noncomputable def upcrossingStep (x : ℕ → ℝ) (a b : ℝ)
    (prev : Option ℕ × Option ℕ) : Option ℕ × Option ℕ :=
  let s := match prev.2 with
    | none => none
    | some t => firstIndexAfter (fun j => x j ≤ a) t
  let t := match s with
    | none => none
    | some j => firstIndexAfter (fun m => b ≤ x m) j
  (s, t)

/-- The source first-passage recursion started at an arbitrary finite index.
The first coordinate at zero is unused; the second coordinate is T₀=start.
none represents +∞. -/
noncomputable def upcrossingStateFrom (x : ℕ → ℝ) (a b : ℝ) (start : ℕ) :
    ℕ → Option ℕ × Option ℕ
  | 0 => (none, some start)
  | n + 1 => upcrossingStep x a b (upcrossingStateFrom x a b start n)

/-- The next high-passage coordinate depends only on the preceding high
passage coordinate, not on the unused low coordinate. -/
theorem upcrossingStep_snd_congr (x : ℕ → ℝ) (a b : ℝ)
    {p q : Option ℕ × Option ℕ} (h : p.2 = q.2) :
    (upcrossingStep x a b p).2 = (upcrossingStep x a b q).2 := by
  cases hp : p.2 <;> cases hq : q.2 <;> simp_all [upcrossingStep]

/-- At start zero, the generalized recursion is the source first-passage
state already recorded in UpcrossingFirstPassage. -/
theorem upcrossingStateFrom_zero_eq_source
    (x : ℕ → ℝ) (a b : ℝ) (n : ℕ) :
    upcrossingStateFrom x a b 0 n = upcrossingFirstPassageState x a b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [upcrossingStateFrom, ih, upcrossingFirstPassageState]
      rfl

/-- Every actual hit after start produces a finite first-hit index. -/
theorem firstIndexAfter_exists_of_hit
    {p : ℕ → Prop} {start m : ℕ} (hm : start ≤ m) (hp : p m) :
    ∃ n, firstIndexAfter p start = some n := by
  classical
  unfold firstIndexAfter
  split
  · exact ⟨_, rfl⟩
  · rename_i h
    exact (h ⟨m, hm, hp⟩).elim

/-- A finite high passage at a later stage implies one at every earlier
stage. -/
theorem upcrossingStateFrom_prev_finite
    (x : ℕ → ℝ) (a b : ℝ) (start n : ℕ) {t : ℕ}
    (h : (upcrossingStateFrom x a b start (n + 1)).2 = some t) :
    ∃ r, (upcrossingStateFrom x a b start n).2 = some r := by
  classical
  cases hprev : (upcrossingStateFrom x a b start n).2 with
  | none =>
      change (upcrossingStep x a b (upcrossingStateFrom x a b start n)).2 = some t at h
      simp [upcrossingStep, hprev] at h
  | some r => exact ⟨r, rfl⟩

/-- A finite high passage at a later stage implies one at every earlier
stage. -/
theorem upcrossingStateFrom_earlier_finite
    (x : ℕ → ℝ) (a b : ℝ) (start : ℕ) :
    ∀ n m, n ≤ m → ∀ t, (upcrossingStateFrom x a b start m).2 = some t →
      ∃ r, (upcrossingStateFrom x a b start n).2 = some r := by
  intro n m hnm
  induction m with
  | zero =>
      intro t ht
      have : n = 0 := by omega
      subst n
      exact ⟨_, ht⟩
  | succ m ih =>
      intro t ht
      by_cases hn : n = m + 1
      · subst n
        exact ⟨t, ht⟩
      · have hnm' : n ≤ m := by omega
        obtain ⟨r, hr⟩ := upcrossingStateFrom_prev_finite x a b start m ht
        exact ih hnm' r hr

/-- A chain starting later is also a chain starting at any earlier index. -/
theorem hasUpcrossingChain_mono_start
    (x : ℕ → ℝ) (a b : ℝ) :
    ∀ k s t, s ≤ t → HasUpcrossingChain x a b k t →
      HasUpcrossingChain x a b k s := by
  intro k
  induction k with
  | zero => simp [HasUpcrossingChain]
  | succ k ih =>
      intro s t hst h
      obtain ⟨i, j, hti, hij, hi, hj, htail⟩ := h
      refine ⟨i, j, le_trans hst hti, hij, hi, hj, htail⟩

/-- If x_t is already above b, a chain allowed to start at t can be shifted
to start at t+1, because its first low visit cannot occur at t. -/
theorem hasUpcrossingChain_shift_start_of_high
    (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) (t : ℕ)
    (ht : b ≤ x t) :
    ∀ k, HasUpcrossingChain x a b k t →
      HasUpcrossingChain x a b k (t + 1) := by
  intro k
  induction k with
  | zero => simp [HasUpcrossingChain]
  | succ k ih =>
      intro h
      obtain ⟨i, j, hti, hij, hi, hj, htail⟩ := h
      have hit : i ≠ t := by
        intro heq
        subst i
        exact (not_le_of_gt hab) (le_trans ht hi)
      have hti' : t + 1 ≤ i := by omega
      exact ⟨i, j, hti', hij, hi, hj, htail⟩

/-- If the first completed crossing is t, later source completions are the
same as the recursion restarted at t (for the high-hit coordinate). -/
theorem upcrossingStateFrom_tail_high
    (x : ℕ → ℝ) (a b : ℝ) (start t : ℕ)
    (hfirst : (upcrossingStateFrom x a b start 1).2 = some t) :
    ∀ n, (upcrossingStateFrom x a b start (n + 1)).2 =
      (upcrossingStateFrom x a b t n).2 := by
  intro n
  induction n with
  | zero => exact hfirst
  | succ n ih =>
      change (upcrossingStep x a b (upcrossingStateFrom x a b start (n + 1))).2 =
        (upcrossingStep x a b (upcrossingStateFrom x a b t n)).2
      exact upcrossingStep_snd_congr x a b ih

/-- A finite first source crossing provides its low and following high hit. -/
theorem upcrossingStateFrom_one_spec
    (x : ℕ → ℝ) (a b : ℝ) (hab : a < b) (start t : ℕ)
    (h : (upcrossingStateFrom x a b start 1).2 = some t) :
    ∃ s, firstIndexAfter (fun j => x j ≤ a) start = some s ∧
      firstIndexAfter (fun j => b ≤ x j) s = some t ∧
      start ≤ s ∧ x s ≤ a ∧ b ≤ x t ∧ s < t := by
  change (upcrossingStep x a b (none, some start)).2 = some t at h
  simp only [upcrossingStep] at h
  cases hs : firstIndexAfter (fun j => x j ≤ a) start with
  | none => simp [hs] at h
  | some s =>
      have ht : firstIndexAfter (fun j => b ≤ x j) s = some t := by
        simpa [hs] using h
      have hsProp := firstIndexAfter_spec hs
      have htProp := firstIndexAfter_spec ht
      have hst : s < t := by
        have hle := hsProp.1.trans htProp.1
        by_contra hnot
        have heq : s = t := by omega
        subst t
        exact (not_le_of_gt hab) (le_trans htProp.2 hsProp.2)
      exact ⟨s, rfl, ht, hsProp.1, hsProp.2, htProp.2, hst⟩

/-- A finite source completion gives an ordered visit chain of the same
length. The recursive first hits themselves are the selected visits. -/
theorem source_completion_implies_chain
    (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) :
    ∀ n start t,
      (upcrossingStateFrom x a b start n).2 = some t →
        HasUpcrossingChain x a b n start := by
  intro n
  induction n with
  | zero =>
      intro start t _
      simp [HasUpcrossingChain]
  | succ n ih =>
      intro start t hfinal
      obtain ⟨t₀, hfirst⟩ := upcrossingStateFrom_earlier_finite
        x a b start 1 (n + 1) (by omega) t hfinal
      obtain ⟨s, hs, ht, hsPropStart, hsLow, htHigh, hst⟩ :=
        upcrossingStateFrom_one_spec x a b hab start t₀ hfirst
      have htailState :
          (upcrossingStateFrom x a b t₀ n).2 = some t := by
        have hrel := upcrossingStateFrom_tail_high x a b start t₀ hfirst n
        exact hrel.symm.trans hfinal
      have htail := ih t₀ t htailState
      have htail' := hasUpcrossingChain_shift_start_of_high x hab t₀ htHigh n htail
      exact ⟨s, t₀, hsPropStart, hst, hsLow, htHigh, htail'⟩

/-- A chain of ordered visits forces the canonical first-passage recursion to
complete the same number of crossings. -/
theorem chain_implies_source_completion
    (x : ℕ → ℝ) {a b : ℝ} :
    ∀ n start, HasUpcrossingChain x a b n start →
      ∃ t, (upcrossingStateFrom x a b start n).2 = some t := by
  intro n
  induction n with
  | zero =>
      intro start _
      exact ⟨start, rfl⟩
  | succ n ih =>
      intro start hchain
      obtain ⟨i, j, hstart, hij, hi, hj, htail⟩ := hchain
      have hsExists := firstIndexAfter_exists_of_hit
        (p := fun j => x j ≤ a) hstart hi
      obtain ⟨s, hs⟩ := hsExists
      have hsMin := firstIndexAfter_min hs hstart hi
      have htExists := firstIndexAfter_exists_of_hit
        (p := fun m => b ≤ x m) (le_trans hsMin (le_of_lt hij)) hj
      obtain ⟨t, ht⟩ := htExists
      have htMin := firstIndexAfter_min ht (le_trans hsMin (le_of_lt hij)) hj
      have hFirst : (upcrossingStateFrom x a b start 1).2 = some t := by
        change (upcrossingStep x a b (none, some start)).2 = some t
        simp [upcrossingStep, hs, ht]
      have htailStart : t ≤ j + 1 := by omega
      have htail' := hasUpcrossingChain_mono_start x a b n t (j + 1) htailStart htail
      obtain ⟨u, hu⟩ := ih t htail'
      have hrel := upcrossingStateFrom_tail_high x a b start t hFirst n
      exact ⟨u, hrel.trans hu⟩


/-- A finite source crossing and an ordered weak-inequality chain of the same
length are equivalent. -/
theorem source_completion_iff_chain
    (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) (n start : ℕ) :
    (∃ t, (upcrossingStateFrom x a b start n).2 = some t) ↔
      HasUpcrossingChain x a b n start := by
  constructor
  · rintro ⟨t, ht⟩
    exact source_completion_implies_chain x hab n start t ht
  · exact chain_implies_source_completion x n start

/-- The finite-completion support is an initial segment: an infinite support
therefore means that every finite number of source crossings is completed. -/
theorem upcrossingCompletionIndices_infinite_iff_arbitrarily_many_chains
    (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) :
    (upcrossingCompletionIndices x a b).Infinite ↔
      ∀ n, HasUpcrossingChain x a b (n + 1) 0 := by
  constructor
  · intro hsInf n
    obtain ⟨m, hm, hnm⟩ := hsInf.exists_gt n
    obtain ⟨t, ht⟩ := hm
    have ht' : (upcrossingStateFrom x a b 0 (m + 1)).2 = some t := by
      simpa [upcrossingCompletionIndices, upcrossingStateFrom_zero_eq_source] using ht
    obtain ⟨u, hu⟩ := upcrossingStateFrom_earlier_finite
      x a b 0 (n + 1) (m + 1) (by omega) t ht'
    exact source_completion_implies_chain x hab (n + 1) 0 u hu
  · intro hall
    apply Set.infinite_of_forall_exists_gt
    intro n
    have hchain := hall (n + 1)
    obtain ⟨t, ht⟩ := chain_implies_source_completion x (n + 2) 0 hchain
    refine ⟨n + 1, ?_, by omega⟩
    change ∃ t, (upcrossingFirstPassageState x a b (n + 2)).2 = some t
    exact ⟨t, by simpa [upcrossingStateFrom_zero_eq_source] using ht⟩

/-- The source count N∞ is infinite exactly when there are source-ordered
upcrossing chains of every finite length. -/
theorem sourceUpcrossingCount_eq_top_iff_arbitrarily_many_chains
    (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) :
    sourceUpcrossingCount x a b = ⊤ ↔
      ∀ n, HasUpcrossingChain x a b (n + 1) 0 := by
  rw [sourceUpcrossingCount_eq_encard]
  simpa [Set.encard_eq_top_iff] using
    (upcrossingCompletionIndices_infinite_iff_arbitrarily_many_chains x hab)

end ProSto.Martingales
