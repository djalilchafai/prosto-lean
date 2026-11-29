import ProSto.Markov.MeanVisitsBeforeReturnTotal

/-!
# One-step decomposition of visits before return

Source: `ch-markov.tex`, lemma `rec-mux-inv`, item (ii), proof around
lines 1779–1799. The course shifts the occupation sum to times `n ≥ 1`,
splits each event according to `X_{n-1}=z`, applies the weak Markov property,
and then sums over time. With zero-based Lean indices, `n` here denotes the
course time `n+1`, and `beforeReturnTime T n` denotes `T*_x > n`.

The one-step weak Markov identity is an explicit premise: constructing a
Markov chain and deriving that conditional identity are separate units.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

/-- The event that time `n` is strictly before return and the chain is at `y`.
-/
def visitBeforeReturnEvent {Ω E : Type*}
    (X : ℕ → Ω → E) (T : Ω → Option ℕ) (n : ℕ) (y : E) : Set Ω :=
  {ω | beforeReturnTime T n ω ∧ X n ω = y}

/-- The shifted visit event at course time `n+1`, on `T*_x > n`. -/
def shiftedVisitBeforeReturnEvent {Ω E : Type*}
    (X : ℕ → Ω → E) (T : Ω → Option ℕ) (n : ℕ) (y : E) : Set Ω :=
  {ω | beforeReturnTime T n ω ∧ X (n + 1) ω = y}

/-- The expected occupation measure, expanded as the sum of probabilities of
the source's visit events. -/
def meanVisitsByEventSum {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → E) (T : Ω → Option ℕ) (y : E) : ℝ≥0∞ :=
  ∑' n : ℕ, P (visitBeforeReturnEvent X T n y)

/-- Expected number of shifted visits at course times `n≥1`, represented by
zero-based time slices. -/
def shiftedVisitsByEventSum {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → E) (T : Ω → Option ℕ) (y : E) : ℝ≥0∞ :=
  ∑' n : ℕ, P (shiftedVisitBeforeReturnEvent X T n y)

/-- Expected shifted number of visits, with time `n+1` indexed by `n`. -/
def expectedShiftedVisitsBeforeReturn {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → E) (T : Ω → Option ℕ) (y : E) : ℝ≥0∞ := by
  classical
  exact ∫⁻ ω, ∑' n : ℕ,
    if beforeReturnTime T n ω ∧ X (n + 1) ω = y then (1 : ℝ≥0∞) else 0 ∂P

/-- A weak-Markov one-step identity on the event that no return has occurred
through time `n`. -/
def WeakMarkovBeforeReturnStep {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → E) (T : Ω → Option ℕ)
    (K : E → E → ℝ≥0∞) : Prop :=
  ∀ n z y,
    P {ω | beforeReturnTime T n ω ∧ X n ω = z ∧ X (n + 1) ω = y} =
      K z y * P (visitBeforeReturnEvent X T n z)

/-- Splitting the shifted visit event by the value at time `n` and applying
the weak-Markov identity gives the source's one-step kernel-flow formula.

The first-return contract matches the source's `T*_x`; it is included in this
source-facing theorem, although the algebraic sum identity itself only needs
the explicit weak-Markov slice identities. -/
theorem shiftedVisits_eq_kernelFlow
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E]
    (P : Measure Ω) (X : ℕ → Ω → E) (x : E) (T : Ω → Option ℕ)
    (K : E → E → ℝ≥0∞)
    (_hFirstReturn : IsFirstReturnTime X x T)
    (hBeforeMeas : ∀ n, MeasurableSet {ω | beforeReturnTime T n ω})
    (hX : ∀ n, Measurable (X n))
    (hStep : WeakMarkovBeforeReturnStep P X T K)
    (y : E) :
    shiftedVisitsByEventSum P X T y =
      ∑' z : E, K z y * meanVisitsByEventSum P X T z := by
  classical
  have hVisitMeas (n : ℕ) (z : E) :
      MeasurableSet (visitBeforeReturnEvent X T n z) := by
    apply (hBeforeMeas n).inter
    exact (measurableSet_singleton z).preimage (hX n)
  have hShiftedMeas (n : ℕ) :
      MeasurableSet (shiftedVisitBeforeReturnEvent X T n y) := by
    apply (hBeforeMeas n).inter
    exact (measurableSet_singleton y).preimage (hX (n + 1))
  have hSliceMeas (n : ℕ) (z : E) :
      MeasurableSet {ω | beforeReturnTime T n ω ∧ X n ω = z ∧ X (n + 1) ω = y} := by
    exact (hBeforeMeas n).inter ((measurableSet_singleton z).preimage (hX n) |>.inter
      ((measurableSet_singleton y).preimage (hX (n + 1))))
  have hSliceDisjoint (n : ℕ) : Pairwise (Function.onFun Disjoint fun z : E =>
      {ω | beforeReturnTime T n ω ∧ X n ω = z ∧ X (n + 1) ω = y}) := by
    intro z₁ z₂ hne
    change Disjoint
      ({ω | beforeReturnTime T n ω ∧ X n ω = z₁ ∧ X (n + 1) ω = y} : Set Ω)
      {ω | beforeReturnTime T n ω ∧ X n ω = z₂ ∧ X (n + 1) ω = y}
    rw [Set.disjoint_left]
    intro ω hz₁ hz₂
    apply hne
    exact hz₁.2.1.symm.trans hz₂.2.1
  have hDecomp (n : ℕ) :
      shiftedVisitBeforeReturnEvent X T n y =
        ⋃ z : E, {ω | beforeReturnTime T n ω ∧ X n ω = z ∧ X (n + 1) ω = y} := by
    ext ω
    simp only [shiftedVisitBeforeReturnEvent, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hn, hnext⟩
      exact ⟨X n ω, hn, rfl, hnext⟩
    · rintro ⟨z, hn, hz, hnext⟩
      exact ⟨hn, hnext⟩
  have hSliceSum (n : ℕ) :
      P (shiftedVisitBeforeReturnEvent X T n y) =
        ∑' z : E, P {ω | beforeReturnTime T n ω ∧ X n ω = z ∧ X (n + 1) ω = y} := by
    rw [hDecomp n, measure_iUnion (hSliceDisjoint n) (hSliceMeas n)]
  calc
    shiftedVisitsByEventSum P X T y
        = ∑' n : ℕ, ∑' z : E,
            P {ω | beforeReturnTime T n ω ∧ X n ω = z ∧ X (n + 1) ω = y} :=
              tsum_congr hSliceSum
    _ = ∑' z : E, ∑' n : ℕ,
          P {ω | beforeReturnTime T n ω ∧ X n ω = z ∧ X (n + 1) ω = y} :=
            ENNReal.tsum_comm
    _ = ∑' z : E, ∑' n : ℕ,
          K z y * P (visitBeforeReturnEvent X T n z) := by
            apply tsum_congr
            intro z
            apply tsum_congr
            intro n
            exact hStep n z y
    _ = ∑' z : E, K z y * meanVisitsByEventSum P X T z := by
          apply tsum_congr
          intro z
          simp only [meanVisitsByEventSum]
          exact ENNReal.tsum_mul_left

/-- The event-sum definition used above agrees with the expected number of
visits used to define `μₓ` in the course. -/
theorem meanVisitsBeforeReturn_eq_eventSum
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E]
    (P : Measure Ω) (X : ℕ → Ω → E) (T : Ω → Option ℕ)
    (hBeforeMeas : ∀ n, MeasurableSet {ω | beforeReturnTime T n ω})
    (hX : ∀ n, Measurable (X n)) (y : E) :
    meanVisitsBeforeReturn P X T y = meanVisitsByEventSum P X T y := by
  classical
  unfold meanVisitsBeforeReturn visitsBeforeReturn meanVisitsByEventSum
  have hterm (n : ℕ) : Measurable (fun ω : Ω =>
      if beforeReturnTime T n ω ∧ X n ω = y then (1 : ℝ≥0∞) else 0) := by
    have hEvent : MeasurableSet {ω | beforeReturnTime T n ω ∧ X n ω = y} := by
      exact (hBeforeMeas n).inter ((measurableSet_singleton y).preimage (hX n))
    exact Measurable.ite hEvent measurable_const measurable_const
  rw [lintegral_tsum (fun n => (hterm n).aemeasurable)]
  apply tsum_congr
  intro n
  have hEvent : MeasurableSet (visitBeforeReturnEvent X T n y) := by
    exact (hBeforeMeas n).inter ((measurableSet_singleton y).preimage (hX n))
  have hIndicator : (fun ω : Ω =>
      if beforeReturnTime T n ω ∧ X n ω = y then (1 : ℝ≥0∞) else 0) =
      Set.indicator (visitBeforeReturnEvent X T n y) (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    by_cases h : beforeReturnTime T n ω ∧ X n ω = y
    · simp [Set.indicator, visitBeforeReturnEvent, h]
    · simp [Set.indicator, visitBeforeReturnEvent, h]
  rw [hIndicator, lintegral_indicator hEvent]
  simp

/-- Tonelli rewrites the expected shifted visit count as the sum over the
one-step events used in the course proof. -/
theorem expectedShiftedVisitsBeforeReturn_eq_eventSum
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E]
    (P : Measure Ω) (X : ℕ → Ω → E) (T : Ω → Option ℕ)
    (hBeforeMeas : ∀ n, MeasurableSet {ω | beforeReturnTime T n ω})
    (hX : ∀ n, Measurable (X n)) (y : E) :
    expectedShiftedVisitsBeforeReturn P X T y = shiftedVisitsByEventSum P X T y := by
  classical
  unfold expectedShiftedVisitsBeforeReturn shiftedVisitsByEventSum
  have hterm (n : ℕ) : Measurable (fun ω : Ω =>
      if beforeReturnTime T n ω ∧ X (n + 1) ω = y then (1 : ℝ≥0∞) else 0) := by
    have hEvent : MeasurableSet (shiftedVisitBeforeReturnEvent X T n y) := by
      exact (hBeforeMeas n).inter
        ((measurableSet_singleton y).preimage (hX (n + 1)))
    exact Measurable.ite hEvent measurable_const measurable_const
  rw [lintegral_tsum (fun n => (hterm n).aemeasurable)]
  apply tsum_congr
  intro n
  have hEvent : MeasurableSet (shiftedVisitBeforeReturnEvent X T n y) := by
    exact (hBeforeMeas n).inter ((measurableSet_singleton y).preimage (hX (n + 1)))
  have hIndicator : (fun ω : Ω =>
      if beforeReturnTime T n ω ∧ X (n + 1) ω = y then (1 : ℝ≥0∞) else 0) =
      Set.indicator (shiftedVisitBeforeReturnEvent X T n y)
        (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    by_cases h : beforeReturnTime T n ω ∧ X (n + 1) ω = y
    · simp [Set.indicator, shiftedVisitBeforeReturnEvent, h]
    · simp [Set.indicator, shiftedVisitBeforeReturnEvent, h]
  rw [hIndicator, lintegral_indicator hEvent]
  simp

/-- Source-facing expected-value form of the weak-Markov decomposition in
`rec-mux-inv` (ii). -/
theorem expectedShiftedVisits_eq_kernelFlow
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E]
    (P : Measure Ω) (X : ℕ → Ω → E) (x : E) (T : Ω → Option ℕ)
    (K : E → E → ℝ≥0∞)
    (hFirstReturn : IsFirstReturnTime X x T)
    (hBeforeMeas : ∀ n, MeasurableSet {ω | beforeReturnTime T n ω})
    (hX : ∀ n, Measurable (X n))
    (hStep : WeakMarkovBeforeReturnStep P X T K)
    (y : E) :
    expectedShiftedVisitsBeforeReturn P X T y =
      ∑' z : E, K z y * meanVisitsBeforeReturn P X T z := by
  rw [expectedShiftedVisitsBeforeReturn_eq_eventSum P X T hBeforeMeas hX y]
  rw [shiftedVisits_eq_kernelFlow P X x T K hFirstReturn hBeforeMeas hX hStep y]
  apply tsum_congr
  intro z
  rw [meanVisitsBeforeReturn_eq_eventSum P X T hBeforeMeas hX z]

end ProSto.Markov
