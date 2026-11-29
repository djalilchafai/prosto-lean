import ProSto.Markov.GreenPotentialFirstHitLaplace

/-!
# Infinite visits after a first hit

Source: `ch-markov.tex`, theorem `MarkovGH`, item (i), lines 768–775. The
argument removes the finite prefix before the first visit, applies the strong
Markov property to the indicator of infinitely many visits, and identifies the
hitting probability with `ρ(x,y)`.

The trajectory law, its first-hit family, and the strong-Markov-at-first-hit
identity remain explicit interfaces. This module does not assume the target
factorization itself.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

/-- The number of visits to `y` on a path, including time zero. -/
def pathVisitCount {E : Type*} [DecidableEq E] (y : E) (ω : ℕ → E) : ℝ≥0∞ :=
  ∑' n : ℕ, if ω n = y then 1 else 0

/-- The positive-time visit count, omitting the finite time-zero term. -/
def pathVisitCountAfterZero {E : Type*} [DecidableEq E]
    (y : E) (ω : ℕ → E) : ℝ≥0∞ :=
  ∑' n : ℕ, if ω (n + 1) = y then 1 else 0

/-- Paths on which `y` is visited infinitely often. -/
def pathInfiniteVisitsSet {E : Type*} [DecidableEq E] (y : E) : Set (ℕ → E) :=
  {ω | pathVisitCount y ω = ⊤}

/-- The return probability `ρ(x,y)=Pˣ(T*_y<∞)` from the course. -/
def returnProbability {E : Type*} [MeasurableSpace E] (P : E → Measure (ℕ → E))
    (T : E → (ℕ → E) → Option ℕ) (x y : E) : ℝ≥0∞ :=
  P x (firstHitAtYEvent (T y) y)

private def natIciEquivVisits (k : ℕ) : ℕ ≃ {n : ℕ // k ≤ n} where
  toFun n := ⟨k + n, by omega⟩
  invFun n := n.1 - k
  left_inv n := by simp
  right_inv n := by
    apply Subtype.ext
    exact Nat.add_sub_of_le n.property

private theorem tsum_ite_nat_le_eq_shift_visits (f : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑' n : ℕ, if k ≤ n then f n else 0) = ∑' n : ℕ, f (k + n) := by
  calc
    (∑' n : ℕ, if k ≤ n then f n else 0) =
        ∑' n : {n : ℕ // k ≤ n}, f n.1 := by
          calc
            (∑' n : ℕ, if k ≤ n then f n else 0) =
                ∑' n : ℕ, Set.indicator {n | k ≤ n} f n := by
                  apply tsum_congr
                  intro n
                  simp [Set.indicator]
            _ = ∑' n : {n : ℕ // k ≤ n}, f n.1 := by
                  symm
                  exact tsum_subtype {n : ℕ | k ≤ n} f
    _ = ∑' n : ℕ, f (k + n) := by
          symm
          exact Equiv.tsum_eq (natIciEquivVisits k) (fun n => f n.1)

/-- Splitting the visit count at zero gives the finite initial indicator plus
all strictly positive-time visits. -/
theorem pathVisitCount_eq_timeZero_add_afterZero
    {E : Type*} [DecidableEq E] (y : E) (ω : ℕ → E) :
    pathVisitCount y ω = (if ω 0 = y then 1 else 0) + pathVisitCountAfterZero y ω := by
  classical
  let g : ℕ → ℝ≥0∞ := fun n => if ω n = y then 1 else 0
  change (∑' n : ℕ, g n) = (if ω 0 = y then 1 else 0) +
    ∑' n : ℕ, if ω (n + 1) = y then 1 else 0
  have hsplit := ENNReal.tsum_eq_add_tsum_ite (f := g) 0
  calc
    (∑' n : ℕ, g n) = g 0 + ∑' n : ℕ,
        @ite ℝ≥0∞ (n = 0) (Classical.propDecidable (n = 0)) 0 (g n) := hsplit
    _ = g 0 + ∑' n : ℕ, if n = 0 then 0 else g n := by
        congr 1
        apply tsum_congr
        intro n
        by_cases hn : n = 0 <;> simp [hn]
    _ = g 0 + ∑' n : ℕ, if 1 ≤ n then g n else 0 := by
        congr 1
        apply tsum_congr
        intro n
        by_cases hn : n = 0 <;> simp [hn]
    _ = g 0 + ∑' n : ℕ, g (1 + n) := by
        rw [tsum_ite_nat_le_eq_shift_visits g 1]
    _ = (if ω 0 = y then 1 else 0) + pathVisitCountAfterZero y ω := by
        simp [g, pathVisitCountAfterZero, Nat.add_comm]

/-- Measurability of the path visit count. -/
theorem pathVisitCount_measurable {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (y : E) :
    Measurable (pathVisitCount y) := by
  classical
  unfold pathVisitCount
  apply Measurable.tsum
  intro n
  exact Measurable.ite
    ((measurableSet_singleton y).preimage
      (measurable_pi_apply n : Measurable (fun ω : ℕ → E => ω n)))
    measurable_const measurable_const

theorem pathInfiniteVisitsSet_measurable {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (y : E) :
    MeasurableSet (pathInfiniteVisitsSet y) := by
  exact (measurableSet_singleton (⊤ : ℝ≥0∞)).preimage
    (pathVisitCount_measurable y)

/-- Indicator of the infinitely-many-visits event, as an `ENNReal` variable. -/
def pathInfiniteVisitsIndicator {E : Type*} [DecidableEq E]
    (y : E) (ω : ℕ → E) : ℝ≥0∞ :=
  if pathVisitCount y ω = ⊤ then 1 else 0

theorem pathInfiniteVisitsIndicator_measurable {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (y : E) :
    Measurable (pathInfiniteVisitsIndicator y) := by
  unfold pathInfiniteVisitsIndicator
  exact Measurable.ite ((measurableSet_singleton (⊤ : ℝ≥0∞)).preimage
    (pathVisitCount_measurable y))
    measurable_const measurable_const

/-- Integrating the indicator gives exactly the probability of infinitely many
visits. -/
theorem lintegral_pathInfiniteVisitsIndicator
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (P : Measure (ℕ → E)) (y : E) :
    (∫⁻ ω, pathInfiniteVisitsIndicator y ω ∂P) = P (pathInfiniteVisitsSet y) := by
  have hInd : (fun ω : ℕ → E => pathInfiniteVisitsIndicator y ω) =
      Set.indicator (pathInfiniteVisitsSet y) (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    by_cases h : pathVisitCount y ω = ⊤ <;>
      simp [pathInfiniteVisitsIndicator, pathInfiniteVisitsSet, Set.indicator, h]
  rw [hInd, lintegral_indicator (pathInfiniteVisitsSet_measurable y)]
  simp

/-- Removing the finite time-zero term does not change whether the visit count
is infinite. -/
theorem pathVisitCount_infinite_iff_afterZero
    {E : Type*} [DecidableEq E] (y : E) (ω : ℕ → E) :
    pathVisitCount y ω = ⊤ ↔ pathVisitCountAfterZero y ω = ⊤ := by
  have hfinite : (if ω 0 = y then (1 : ℝ≥0∞) else 0) ≠ ⊤ := by
    split_ifs <;> simp
  rw [pathVisitCount_eq_timeZero_add_afterZero]
  simp only [ENNReal.add_eq_top]
  tauto

/-- The positive-time count equals the count after shifting to the first hit,
with zero assigned to paths on which the hit never occurs. -/
theorem pathVisitCountAfterZero_eq_masked_shift
    {E : Type*} [DecidableEq E]
    (T : (ℕ → E) → Option ℕ) (y : E)
    (hFirst : ∀ ω, IsFirstHitTime y T ω) (ω : ℕ → E) :
    pathVisitCountAfterZero y ω =
      if (T ω).isSome then pathVisitCount y (pathShiftAtFirstHit T ω) else 0 := by
  have hSource := congrFun (visitCount_afterZero_eq_postFirstHitVisits T y hFirst) ω
  cases hT : T ω <;>
    simpa [pathVisitCount, pathVisitCountAfterZero, postFirstHitVisits,
      pathShiftAtFirstHit, hT] using hSource

/-- Infinite visits are equivalent pathwise to a finite first hit followed
by infinitely many visits on the shifted path. -/
theorem pathInfiniteVisits_iff_firstHit_shift
    {E : Type*} [DecidableEq E]
    (T : (ℕ → E) → Option ℕ) (y : E)
    (hFirst : ∀ ω, IsFirstHitTime y T ω) (ω : ℕ → E) :
    ω ∈ pathInfiniteVisitsSet y ↔
      (T ω).isSome ∧ pathShiftAtFirstHit T ω ∈ pathInfiniteVisitsSet y := by
  change pathVisitCount y ω = ⊤ ↔
    (T ω).isSome ∧ pathVisitCount y (pathShiftAtFirstHit T ω) = ⊤
  rw [pathVisitCount_infinite_iff_afterZero y ω,
    pathVisitCountAfterZero_eq_masked_shift T y hFirst ω]
  cases T ω <;> simp

/-- Identification of the finite-hit event with the source event
`{T*_y < ∞, X_{T*_y}=y}`. -/
theorem firstHitIsSome_eq_firstHitAtYEvent
    {E : Type*} (T : (ℕ → E) → Option ℕ) (y : E)
    (hFirst : ∀ ω, IsFirstHitTime y T ω) :
    {ω | (T ω).isSome} = firstHitAtYEvent T y := by
  ext ω
  cases hT : T ω with
  | none => simp [firstHitAtYEvent, hT]
  | some t =>
      have hret := hFirst ω
      simp only [IsFirstHitTime, hT] at hret
      simp [firstHitAtYEvent, hT, hret.2.1]

/-- The source event defining `ρ(x,y)` is measurable: it is the countable
union of the measurable fibers of the first-hit time. -/
theorem firstHitAtYEvent_measurable {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E]
    (T : E → (ℕ → E) → Option ℕ) (y : E)
    (hFirst : IsFirstHitFamily T) :
    MeasurableSet (firstHitAtYEvent (T y) y) := by
  rw [← firstHitIsSome_eq_firstHitAtYEvent (T y) y (hFirst y)]
  have hSet : {ω : ℕ → E | (T y ω).isSome} =
      ⋃ t : ℕ, {ω | T y ω = some t} := by
    ext ω
    cases hT : T y ω <;> simp [hT]
  rw [hSet]
  exact MeasurableSet.iUnion fun t => measurable_firstHitFiber T hFirst y t

/-- The return probability is taken on the measurable first-hit event. -/
theorem returnProbability_event_measurable {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E]
    (T : E → (ℕ → E) → Option ℕ)
    (hFirst : IsFirstHitFamily T) (y : E) :
    MeasurableSet (firstHitAtYEvent (T y) y) :=
  firstHitAtYEvent_measurable T y hFirst

/-- The exact source factorization in `MarkovGH` (i). The only probabilistic
input is the general strong-Markov interface at the first-hit time. -/
theorem probability_infiniteVisits_eq_hitProbability_mul
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (P : E → Measure (ℕ → E)) (T : E → (ℕ → E) → Option ℕ)
    (hFirst : IsFirstHitFamily T)
    (hStrong : StrongMarkovAtFirstHit P T) (x y : E) :
    P x (pathInfiniteVisitsSet y) =
      P y (pathInfiniteVisitsSet y) * returnProbability P T x y := by
  let f : (ℕ → E) → ℝ≥0∞ := pathInfiniteVisitsIndicator y
  have hfMeas : Measurable f := pathInfiniteVisitsIndicator_measurable y
  have hf : AEMeasurable f (P y) := hfMeas.aemeasurable
  have hMaskedEq : (fun ω => if (T y ω).isSome then
      f (pathShiftAtFirstHit (T y) ω) else 0) =
      (fun ω => firstHitLaplaceWeight (T y) 0 ω *
        f (pathShiftAtFirstHit (T y) ω)) := by
    funext ω
    rw [firstHitLaplaceWeight_eq_match]
    cases T y ω <;> simp [laplaceWeight]
  have hMaskedMeas : Measurable (fun ω => if (T y ω).isSome then
      f (pathShiftAtFirstHit (T y) ω) else 0) := by
    rw [hMaskedEq]
    exact measurable_firstHitStrongMarkovIntegrand T hFirst y 0 f hfMeas
  have hStrong' := hStrong x y f hf
  have hIntegrand : (fun ω => if (T y ω).isSome then
      f (pathShiftAtFirstHit (T y) ω) else 0) = f := by
    funext ω
    have hiff := pathInfiniteVisits_iff_firstHit_shift (T y) y
      (fun ω => hFirst y ω) ω
    have hiff' : pathVisitCount y ω = ⊤ ↔
        (T y ω).isSome ∧ pathVisitCount y (pathShiftAtFirstHit (T y) ω) = ⊤ := by
      simpa [pathInfiniteVisitsSet] using hiff
    change (if (T y ω).isSome then
        (if pathVisitCount y (pathShiftAtFirstHit (T y) ω) = ⊤ then 1 else 0)
        else 0) = (if pathVisitCount y ω = ⊤ then 1 else 0)
    by_cases hhit : (T y ω).isSome
    · simp [hhit]
      have hEq : pathVisitCount y ω = ⊤ ↔
          pathVisitCount y (pathShiftAtFirstHit (T y) ω) = ⊤ := by
        simpa [hhit] using hiff'
      by_cases hs : pathVisitCount y (pathShiftAtFirstHit (T y) ω) = ⊤ <;>
        simp [hs, hEq]
    · simp [hhit]
      have hnot : pathVisitCount y ω ≠ ⊤ := by
        intro hinf
        exact hhit (hiff'.mp hinf).1
      simp [hnot]
  have hEvent := firstHitIsSome_eq_firstHitAtYEvent (T y) y
    (fun ω => hFirst y ω)
  calc
    P x (pathInfiniteVisitsSet y) = ∫⁻ ω, f ω ∂P x := by
      symm
      exact lintegral_pathInfiniteVisitsIndicator (P x) y
    _ = ∫⁻ ω, if (T y ω).isSome then
          f (pathShiftAtFirstHit (T y) ω) else 0 ∂P x := by
            exact lintegral_congr (fun ω => (congrFun hIntegrand ω).symm)
    _ = P x {ω | (T y ω).isSome} * ∫⁻ ω, f ω ∂P y := hStrong'
    _ = P y (pathInfiniteVisitsSet y) * returnProbability P T x y := by
          rw [hEvent, ← lintegral_pathInfiniteVisitsIndicator (P y) y]
          unfold returnProbability
          exact mul_comm _ _
