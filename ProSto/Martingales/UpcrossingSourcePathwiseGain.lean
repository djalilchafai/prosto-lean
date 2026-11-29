import ProSto.Martingales.UpcrossingSourceHoldings

/-!
# Source interval telescoping and pathwise upcrossing gain

Source: `ch-martingales.tex:doobup`, lines 2169–2183. The low-level bounded
crossing interval telescoping proof matches the source sum over completed
crossings plus one unfinished interval. A zero terminal increment (freezing
the path at n) reconciles its strict-before convention with source T_k≤n.
The strategy is proved equal to the source strategy before applying that
pathwise lemma; no packaged upcrossing expectation inequality is used.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The exact source positive-part process. -/
def sourceUpcrossingPositivePart {Ω : Type*} (X : ℕ → Ω → ℝ) (a : ℝ) : ℕ → Ω → ℝ :=
  fun k ω => (X k ω - a)⁺

/-- Freeze only after the source terminal index; through n this is the same
path, and the added terminal increment n→n+1 is zero. -/
def sourceUpcrossingFrozenAt {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) : ℕ → Ω → ℝ :=
  fun k => X (min k n)

/-- Bounded hitting before N depends only on the original path before N. -/
theorem sourceHitting_eq_of_prefix
    {Ω β : Type*} (u v : ℕ → Ω → β) (s : Set β) (ω : Ω) (start N : ℕ)
    (hPrefix : ∀ i, i < N → u i ω = v i ω) :
    hittingBtwn u s start N ω = hittingBtwn v s start N ω := by
  have hEq (i : ℕ) (hi : i < N) : hittingBtwn u s start N ω ≤ i ↔ hittingBtwn v s start N ω ≤ i := by
    rw [hittingBtwn_le_iff_of_lt i hi, hittingBtwn_le_iff_of_lt i hi]
    constructor <;> rintro ⟨j, hj, hmem⟩
    · exact ⟨j, hj, by rwa [← hPrefix j (hj.2.trans_lt hi)]⟩
    · exact ⟨j, hj, by rwa [hPrefix j (hj.2.trans_lt hi)]⟩
  apply le_antisymm
  · by_cases h : hittingBtwn v s start N ω < N
    · exact (hEq _ h).mpr le_rfl
    · exact (hittingBtwn_le _).trans (Nat.le_of_not_gt h)
  · by_cases h : hittingBtwn u s start N ω < N
    · exact (hEq _ h).mp le_rfl
    · exact (hittingBtwn_le _).trans (Nat.le_of_not_gt h)

/-- Both recursive crossing times are unchanged by an equal pre-N prefix. -/
theorem sourceCrossings_eq_of_prefix
    {Ω : Type*} (u v : ℕ → Ω → ℝ) (a b : ℝ) (ω : Ω) (N k : ℕ)
    (hPrefix : ∀ i, i < N → u i ω = v i ω) :
    upperCrossingTime a b u N k ω = upperCrossingTime a b v N k ω ∧
      lowerCrossingTime a b u N k ω = lowerCrossingTime a b v N k ω := by
  have hHigh : ∀ k, upperCrossingTime a b u N k ω = upperCrossingTime a b v N k ω := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        have hLow : lowerCrossingTime a b u N k ω = lowerCrossingTime a b v N k ω := by
          unfold lowerCrossingTime
          rw [ih]
          exact sourceHitting_eq_of_prefix u v (Set.Iic a) ω _ N hPrefix
        rw [upperCrossingTime_succ_eq, upperCrossingTime_succ_eq, hLow]
        exact sourceHitting_eq_of_prefix u v (Set.Ici b) ω _ N hPrefix
  refine ⟨hHigh k, ?_⟩
  unfold lowerCrossingTime
  rw [hHigh k]
  exact sourceHitting_eq_of_prefix u v (Set.Iic a) ω _ N hPrefix

/-- Source crossing times before n+1 are unchanged by freezing at n. -/
theorem sourceFrozen_crossings_eq
    {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℝ) (ω : Ω) (n k : ℕ) :
    upperCrossingTime a b (sourceUpcrossingFrozenAt X n) (n + 1) k ω = upperCrossingTime a b X (n + 1) k ω ∧
      lowerCrossingTime a b (sourceUpcrossingFrozenAt X n) (n + 1) k ω = lowerCrossingTime a b X (n + 1) k ω := by
  apply sourceCrossings_eq_of_prefix
  intro i hi
  simp [sourceUpcrossingFrozenAt, min_eq_left (Nat.le_of_lt_succ hi)]

/-- Positive-part transformation and the terminal zero increment preserve
the actual bounded source trading strategy. -/
theorem sourceFrozen_positive_strategy_eq
    {Ω : Type*} (X : ℕ → Ω → ℝ) {a b : ℝ} (hab : a < b) (n k : ℕ) (ω : Ω) :
    upcrossingStrat 0 (b - a) (sourceUpcrossingPositivePart (sourceUpcrossingFrozenAt X n) a) (n + 1) k ω =
      upcrossingStrat a b X (n + 1) k ω := by
  unfold upcrossingStrat
  apply Finset.sum_congr rfl
  intro j hj
  have hPos (i : ℕ) := crossing_pos_eq (f := sourceUpcrossingFrozenAt X n) (N := n + 1) (n := i) hab
  change (Set.Ico (lowerCrossingTime 0 (b - a) (fun i ω => (sourceUpcrossingFrozenAt X n i ω - a)⁺) (n + 1) j ω)
    (upperCrossingTime 0 (b - a) (fun i ω => (sourceUpcrossingFrozenAt X n i ω - a)⁺) (n + 1) (j + 1) ω)).indicator 1 k = _
  rw [(hPos j).2, (hPos (j + 1)).1, (sourceFrozen_crossings_eq X a b ω n j).2,
    (sourceFrozen_crossings_eq X a b ω n (j + 1)).1]

/-- Source count through n is the count used by the interval telescoping
lemma after freezing and positive-part transformation. -/
theorem sourceFrozen_positive_count_eq
    {Ω : Type*} (X : ℕ → Ω → ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) (ω : Ω) :
    upcrossingsBefore 0 (b - a) (sourceUpcrossingPositivePart (sourceUpcrossingFrozenAt X n) a) (n + 1) ω =
      sourceUpcrossingsAt (fun i => X i ω) a b n := by
  change upcrossingsBefore 0 (b - a) (fun i ω => (sourceUpcrossingFrozenAt X n i ω - a)⁺) (n + 1) ω = _
  rw [upcrossingsBefore_pos_eq hab, sourceUpcrossingsAt_eq_bounded_count X hab ω n]
  unfold upcrossingsBefore
  congr 1
  ext i
  change upperCrossingTime a b (sourceUpcrossingFrozenAt X n) (n + 1) i ω < n + 1 ↔
    upperCrossingTime a b X (n + 1) i ω < n + 1
  rw [(sourceFrozen_crossings_eq X a b ω n i).1]

/-- Actual source pathwise gain bound, with the inclusive source count and
the derived recursive-interval holding strategy. -/
theorem sourceUpcrossing_pathwise_gain
    {Ω : Type*} (X : ℕ → Ω → ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) (ω : Ω) :
    (b - a) * (sourceUpcrossingsAt (fun i => X i ω) a b n : ℝ) ≤
      discreteTransform (sourceUpcrossingHolding X a b n) (sourceUpcrossingPositivePart X a) n ω := by
  let W := sourceUpcrossingPositivePart (sourceUpcrossingFrozenAt X n) a
  have hGain := mul_upcrossingsBefore_le (f := W) (N := n + 1) (ω := ω)
    (a := 0) (b := b - a) (show 0 ≤ W (n + 1) ω from posPart_nonneg _) (sub_pos.mpr hab)
  rw [sub_zero, sourceFrozen_positive_count_eq X hab n ω] at hGain
  have hSum : (∑ k ∈ Finset.range (n + 1), upcrossingStrat 0 (b - a) W (n + 1) k ω * (W (k + 1) - W k) ω) =
      discreteTransform (sourceUpcrossingHolding X a b n) (sourceUpcrossingPositivePart X a) n ω := by
    rw [Finset.sum_range_succ, sourceUpcrossing_transform_range]
    have hLast : (W (n + 1) - W n) ω = 0 := by simp [W, sourceUpcrossingPositivePart, sourceUpcrossingFrozenAt]
    rw [hLast, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    rw [sourceFrozen_positive_strategy_eq X hab n k ω]
    simp [W, sourceUpcrossingPositivePart, sourceUpcrossingFrozenAt, sourceUpcrossingHolding,
      min_eq_left (Nat.le_of_lt hk'), min_eq_left (Nat.succ_le_of_lt hk')]
  exact hSum ▸ hGain

end ProSto.Martingales
