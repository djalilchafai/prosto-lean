import ProSto.Martingales.SourceUpcrossingConstruction

/-!
# The union formula for `{S_k ≤ n}` ("idem pour `S_k`")

Source: `ch-martingales.tex`, lines 2130–2135. After the displayed union formula
for `{T_k(X) ≤ n}`, the source states "(idem pour `S_k`)": for `k ≥ 1`,
`{S_k(X) ≤ n} = ⋃_{0 ≤ m_1 < n_1 < ⋯ < n_{k-1} < m_k ≤ n}
  {X_{m_1} ≤ a, X_{n_1} ≥ b, …, X_{n_{k-1}} ≥ b, X_{m_k} ≤ a} ∈ ℱ_n`.
With the Lean index `k ↦ k+1`, the chain consists of `k` low–high pairs followed
by one final low visit. The proof appends high values after time `n` and reduces
the statement to the accepted formula for `T_{k+1}`.
-/

open MeasureTheory Filter

namespace ProSto.Martingales

open Classical

/-- `k` ordered low–high pairs followed by one low visit:
`start ≤ m₁ < n₁ < ⋯ < m_k < n_k < m_{k+1} ≤ n` with `x_{m_i} ≤ a`, `x_{n_i} ≥ b`. -/
def SourceBoundedStartChain (x : ℕ → ℝ) (a b : ℝ) (n : ℕ) : ℕ → ℕ → Prop
  | 0, start => ∃ i : ℕ, start ≤ i ∧ i ≤ n ∧ x i ≤ a
  | k + 1, start =>
      ∃ i j : ℕ, start ≤ i ∧ i < j ∧ j ≤ n ∧ x i ≤ a ∧ b ≤ x j ∧
        SourceBoundedStartChain x a b n k (j + 1)

private noncomputable def sourceHighAfter (x : ℕ → ℝ) (b : ℝ) (n : ℕ) : ℕ → ℝ :=
  fun i => if i ≤ n then x i else b

private theorem startChain_start_le (x : ℕ → ℝ) (a b : ℝ) (n : ℕ) :
    ∀ k start, SourceBoundedStartChain x a b n k start → start ≤ n := by
  intro k
  induction k with
  | zero => rintro start ⟨i, h1, h2, -⟩; omega
  | succ k ih => rintro start ⟨i, j, h1, h2, h3, -⟩; omega

private theorem chain_highAfter_iff (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∀ k start, SourceBoundedUpcrossingChain (sourceHighAfter x b n) a b (n + 1) (k + 1) start ↔
      SourceBoundedStartChain x a b n k start := by
  have hlow : ∀ i, sourceHighAfter x b n i ≤ a → i ≤ n ∧ x i ≤ a := by
    intro i hi
    by_cases h : i ≤ n
    · simp only [sourceHighAfter, ite_eq_left h] at hi; exact ⟨h, hi⟩
    · simp only [sourceHighAfter, ite_eq_right h] at hi; linarith
  intro k
  induction k with
  | zero =>
      intro start
      simp only [SourceBoundedUpcrossingChain, SourceBoundedStartChain, and_true]
      constructor
      · rintro ⟨i, j, hs, -, -, hi, -⟩
        exact ⟨i, hs, (hlow i hi).1, (hlow i hi).2⟩
      · rintro ⟨i, hs, hin, hi⟩
        refine ⟨i, n + 1, hs, by omega, le_rfl, ?_, ?_⟩
        · simpa [sourceHighAfter, hin] using hi
        · simp [sourceHighAfter]
  | succ k ih =>
      intro start
      simp only [SourceBoundedUpcrossingChain] at ih ⊢
      simp only [SourceBoundedStartChain]
      constructor
      · rintro ⟨i, j, hs, hij, -, hi, hj, ht⟩
        have ht' := (ih (j + 1)).1 ht
        have hjn : j ≤ n := by
          have := startChain_start_le x a b n k (j + 1) ht'; omega
        refine ⟨i, j, hs, hij, hjn, (hlow i hi).2, ?_, ht'⟩
        simpa [sourceHighAfter, hjn] using hj
      · rintro ⟨i, j, hs, hij, hjn, hi, hj, ht⟩
        refine ⟨i, j, hs, hij, by omega, ?_, ?_, (ih (j + 1)).2 ht⟩
        · simpa [sourceHighAfter, show i ≤ n by omega] using hi
        · simpa [sourceHighAfter, hjn] using hj

private theorem sourceS_le_iff_clip (x : ℕ → ℝ) (a b : ℝ) (n k : ℕ) :
    sourceS x a b (k + 1) ≤ (n : WithTop ℕ) ↔
      lowerCrossingTime a b (fun i (_ : Unit) => x i) (n + 1) k () < n + 1 := by
  rw [← sourceCrossing_low_clip_eq (fun i (_ : Unit) => x i) a b () (n + 1) k]
  unfold sourceS
  cases (upcrossingFirstPassageState x a b (k + 1)).1 <;>
    simp [sourceUpcrossingOptionTime, sourceCrossingClip]

/-- Pathwise form of "(idem pour `S_k`)": `S_{k+1}(x) ≤ n` iff there are
`0 ≤ m₁ < n₁ < ⋯ < n_k < m_{k+1} ≤ n` with `x_{m_i} ≤ a` and `x_{n_i} ≥ b`. -/
theorem source_sourceS_le_iff_bounded_start_chain (x : ℕ → ℝ) {a b : ℝ} (hab : a < b)
    (n k : ℕ) :
    sourceS x a b (k + 1) ≤ (n : WithTop ℕ) ↔ SourceBoundedStartChain x a b n k 0 := by
  set y := sourceHighAfter x b n with hy
  -- `S_{k+1}` only depends on the prefix `x_0, …, x_n`.
  have hpre : sourceS x a b (k + 1) ≤ (n : WithTop ℕ) ↔
      sourceS y a b (k + 1) ≤ (n : WithTop ℕ) := by
    rw [sourceS_le_iff_clip, sourceS_le_iff_clip,
      (sourceCrossings_eq_of_prefix (fun i (_ : Unit) => x i) (fun i (_ : Unit) => y i)
        a b () (n + 1) k (fun i hi => by
          simp [hy, sourceHighAfter, Nat.le_of_lt_succ hi])).2]
  -- For the extended path, `S_{k+1} ≤ n` iff `T_{k+1} ≤ n + 1`.
  have hST : sourceS y a b (k + 1) ≤ (n : WithTop ℕ) ↔
      sourceT y a b (k + 1) ≤ ((n + 1 : ℕ) : WithTop ℕ) := by
    constructor
    · intro h
      cases hS : (upcrossingFirstPassageState y a b (k + 1)).1 with
      | none => simp [sourceS, hS, sourceUpcrossingOptionTime] at h
      | some s =>
          have hs : s ≤ n := by
            simpa [sourceS, hS, sourceUpcrossingOptionTime] using h
          have hT : (upcrossingFirstPassageState y a b (k + 1)).2 =
              firstIndexAfter (fun m => b ≤ y m) s := by
            have := (source_upcrossing_recursion y a b k).2.2.1
            rw [this, hS]
          have hhit : b ≤ y (n + 1) := by simp [hy, sourceHighAfter]
          obtain ⟨t, ht⟩ := firstIndexAfter_exists_of_hit (p := fun m => b ≤ y m)
            (by omega : s ≤ n + 1) hhit
          have htle := firstIndexAfter_min ht (by omega : s ≤ n + 1) hhit
          rw [sourceT_le_nat_iff]
          exact ⟨t, hT.trans ht, htle⟩
    · intro h
      have hle := ((source_upcrossing_times_interlace y a b k).2).trans h
      cases hS : (upcrossingFirstPassageState y a b (k + 1)).1 with
      | none => simp [sourceS, hS, sourceUpcrossingOptionTime] at hle
      | some s =>
          have hs : s ≤ n + 1 := by
            simp only [sourceS, hS, sourceUpcrossingOptionTime] at hle
            exact WithTop.coe_le_coe.mp hle
          have hlowS : y s ≤ a := by
            have h1 := (source_upcrossing_recursion y a b k).2.1
            rw [hS] at h1
            revert h1
            split
            · intro h1; simp at h1
            · intro h1; exact (firstIndexAfter_spec h1.symm).2
          have hsn : s ≤ n := by
            by_contra hc
            have : s = n + 1 := by omega
            subst this
            simp [hy, sourceHighAfter] at hlowS
            linarith
          simpa [sourceS, hS, sourceUpcrossingOptionTime] using hsn
  rw [hpre, hST, source_sourceT_le_iff_bounded_chain y hab (n + 1) (k + 1),
    chain_highAfter_iff x hab n k 0]

/-- The bounded start-chain event only involves `X_0, …, X_n`, hence lies in `ℱ_n`. -/
theorem measurableSet_bounded_start_chain
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (a b : ℝ) (n : ℕ) :
    ∀ k start, MeasurableSet[ℱ n]
      {ω | SourceBoundedStartChain (fun i => X i ω) a b n k start} := by
  have hmeas : ∀ i, i ≤ n → Measurable[ℱ n] (X i) := fun i hi =>
    ((hX i).mono (ℱ.mono hi)).measurable
  intro k
  induction k with
  | zero =>
      intro start
      have hset : {ω | SourceBoundedStartChain (fun i => X i ω) a b n 0 start} =
          ⋃ i : ℕ, ⋃ (_ : start ≤ i ∧ i ≤ n), {ω | X i ω ≤ a} := by
        ext ω
        simp only [SourceBoundedStartChain, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨i, h1, h2, h3⟩; exact ⟨i, ⟨h1, h2⟩, h3⟩
        · rintro ⟨i, ⟨h1, h2⟩, h3⟩; exact ⟨i, h1, h2, h3⟩
      rw [hset]
      exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
        measurableSet_le (hmeas i hi.2) measurable_const
  | succ k ih =>
      intro start
      have hset : {ω | SourceBoundedStartChain (fun i => X i ω) a b n (k + 1) start} =
          ⋃ i : ℕ, ⋃ j : ℕ, ⋃ (_ : start ≤ i ∧ i < j ∧ j ≤ n),
            ({ω | X i ω ≤ a} ∩ {ω | b ≤ X j ω}) ∩
              {ω | SourceBoundedStartChain (fun i => X i ω) a b n k (j + 1)} := by
        ext ω
        simp only [SourceBoundedStartChain, Set.mem_ofPred_eq, Set.mem_iUnion,
          Set.mem_inter_iff, exists_prop]
        constructor
        · rintro ⟨i, j, h1, h2, h3, h4, h5, h6⟩; exact ⟨i, j, ⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩
        · rintro ⟨i, j, ⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩; exact ⟨i, j, h1, h2, h3, h4, h5, h6⟩
      rw [hset]
      refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
        MeasurableSet.iUnion fun hij => ?_
      exact ((measurableSet_le (hmeas i (by omega)) measurable_const).inter
        (measurableSet_le measurable_const (hmeas j hij.2.2))).inter (ih (j + 1))

/-- Source lines 2130–2135, "(idem pour `S_k`)": for an adapted process,
`{S_{k+1}(X) ≤ n}` equals the union over
`0 ≤ m₁ < n₁ < ⋯ < n_k < m_{k+1} ≤ n` of
`{X_{m₁} ≤ a, X_{n₁} ≥ b, …, X_{n_k} ≥ b, X_{m_{k+1}} ≤ a}`, and it lies in `ℱ_n`. -/
theorem source_sourceS_event_union_formula
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    {a b : ℝ} (hab : a < b) (k n : ℕ) :
    {ω | sourceS (fun i => X i ω) a b (k + 1) ≤ (n : WithTop ℕ)} =
      {ω | SourceBoundedStartChain (fun i => X i ω) a b n k 0} ∧
    MeasurableSet[ℱ n] {ω | sourceS (fun i => X i ω) a b (k + 1) ≤ (n : WithTop ℕ)} := by
  have heq : {ω | sourceS (fun i => X i ω) a b (k + 1) ≤ (n : WithTop ℕ)} =
      {ω | SourceBoundedStartChain (fun i => X i ω) a b n k 0} := by
    ext ω
    exact source_sourceS_le_iff_bounded_start_chain (fun i => X i ω) hab n k
  exact ⟨heq, heq ▸ measurableSet_bounded_start_chain ℱ X hX a b n k 0⟩

end ProSto.Martingales
