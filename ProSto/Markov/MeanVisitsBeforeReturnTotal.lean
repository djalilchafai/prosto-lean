import Mathlib

/-!
# Total mass of the mean occupation measure before return

Source: `ch-markov.tex`, lemma `rec-mux-inv`, item (i), first sentence of
the proof (around lines 1756–1757). The course applies positive
Fubini–Tonelli to commute the sum over states with the expected occupation
sum. This module proves that identity for an abstract discrete-state process
and an Option-valued return time (`none` denotes an infinite return time).
It does not formalize the later items of the lemma.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

/-- `n` occurs strictly before the return time. `none` represents an infinite
return time, so every finite `n` occurs before it. -/
def beforeReturnTime (T : Ω → Option ℕ) (n : ℕ) (ω : Ω) : Prop :=
  match T ω with
  | none => True
  | some t => n < t

/-- ENNReal encoding of a return time: a finite time is its natural value,
and an infinite return time is `∞`. -/
def optionNatToENNReal : Option ℕ → ℝ≥0∞
  | none => ⊤
  | some t => t

/-- `T ω` is the first return time to `x` after time zero. A finite value is
positive, is a visit to `x`, and has no earlier positive visit; `none` means
there is no visit to `x` at any positive time. The initial state is `x`. -/
def IsFirstReturnTime {Ω E : Type*} (X : ℕ → Ω → E) (x : E)
    (T : Ω → Option ℕ) : Prop :=
  ∀ ω, X 0 ω = x ∧ match T ω with
    | none => ∀ n, 0 < n → X n ω ≠ x
    | some t => 0 < t ∧ X t ω = x ∧ ∀ k, 0 < k → k < t → X k ω ≠ x

/-- The number of finite times strictly before the return time. -/
def returnTimeCount {Ω : Type*} (T : Ω → Option ℕ) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact ∑' n : ℕ, if beforeReturnTime T n ω then (1 : ℝ≥0∞) else 0

/-- The number of visits to `y` strictly before the return time. This is the
ENNReal encoding of `∑_{n=0}^{T*-1} 1_{X_n=y}` from the course. -/
def visitsBeforeReturn {Ω E : Type*}
    (X : ℕ → Ω → E) (T : Ω → Option ℕ) (y : E) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact ∑' n : ℕ,
    if beforeReturnTime T n ω ∧ X n ω = y then (1 : ℝ≥0∞) else 0

/-- Expected number of visits to `y` strictly before the return time. -/
def meanVisitsBeforeReturn {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → E) (T : Ω → Option ℕ) (y : E) : ℝ≥0∞ := by
  classical
  exact ∫⁻ ω, visitsBeforeReturn X T y ω ∂P

/-- Expected return duration, written as the expected number of finite times
strictly before the return. -/
def expectedReturnDuration {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : Ω → Option ℕ) : ℝ≥0∞ := by
  classical
  exact ∫⁻ ω, returnTimeCount T ω ∂P

private theorem tsum_nat_indicator_lt (t : ℕ) :
    (∑' n : ℕ, if n < t then (1 : ℝ≥0∞) else 0) = t := by
  classical
  calc
    (∑' n : ℕ, if n < t then (1 : ℝ≥0∞) else 0)
        = ∑' n : ℕ, (Finset.range t : Set ℕ).indicator (fun _ => (1 : ℝ≥0∞)) n := by
            congr 1
            funext n
            simp [Set.indicator]
    _ = ∑ n ∈ Finset.range t, (1 : ℝ≥0∞) := (sum_eq_tsum_indicator _ _).symm
    _ = t := by simp

/-- Counting finite times before a return recovers the return time itself,
including the infinite case. This identifies the course's expected time with
the integral of the source-valued return time. -/
private theorem tsum_beforeReturnTime_eq_optionNatToENNReal
    {Ω : Type*} (T : Ω → Option ℕ) (ω : Ω) :
    returnTimeCount T ω = optionNatToENNReal (T ω) := by
  classical
  cases hT : T ω with
  | none => simp [returnTimeCount, beforeReturnTime, hT, optionNatToENNReal]
  | some t =>
      simp [returnTimeCount, beforeReturnTime, hT, optionNatToENNReal,
        tsum_nat_indicator_lt]

/-- The count used for expected return duration is the ENNReal-valued return
time, with an infinite return time represented by `∞`. -/
theorem expectedReturnDuration_eq_lintegral_optionNatToENNReal
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : Ω → Option ℕ) :
    expectedReturnDuration P T = ∫⁻ ω, optionNatToENNReal (T ω) ∂P := by
  unfold expectedReturnDuration
  apply lintegral_congr_ae
  filter_upwards with ω
  exact tsum_beforeReturnTime_eq_optionNatToENNReal T ω

/-- The total mass of the expected occupation measure is the expected return
duration. The proof is the positive Fubini–Tonelli interchange from the
course: first interchange the countable state sum with the integral, then
interchange the state and time sums. -/
theorem tsum_meanVisitsBeforeReturn_eq_expectedReturnDuration
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E]
    (P : Measure Ω) (X : ℕ → Ω → E) (T : Ω → Option ℕ)
    (hBeforeMeas : ∀ n, MeasurableSet {ω | beforeReturnTime T n ω})
    (hX : ∀ n, Measurable (X n)) :
    (∑' y : E, meanVisitsBeforeReturn P X T y) =
      expectedReturnDuration P T := by
  classical
  unfold meanVisitsBeforeReturn visitsBeforeReturn expectedReturnDuration
  have hterm : ∀ y n, Measurable (fun ω : Ω =>
      if beforeReturnTime T n ω ∧ X n ω = y then (1 : ℝ≥0∞) else 0) := by
    intro y n
    have hEq : MeasurableSet {ω | X n ω = y} :=
      (measurableSet_singleton y).preimage (hX n)
    have hEvent : MeasurableSet {ω | beforeReturnTime T n ω ∧ X n ω = y} :=
      (hBeforeMeas n).inter hEq
    exact Measurable.ite hEvent measurable_const measurable_const
  rw [← lintegral_tsum (fun y => (Measurable.tsum (hterm y)).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards with ω
  rw [tsum_comm]
  calc
    (∑' n : ℕ, ∑' y : E,
        if beforeReturnTime T n ω ∧ X n ω = y then (1 : ℝ≥0∞) else 0)
        = ∑' n : ℕ, if beforeReturnTime T n ω then (1 : ℝ≥0∞) else 0 := by
      apply tsum_congr
      intro n
      by_cases hn : beforeReturnTime T n ω
      · simp only [hn, true_and, ite_eq_left]
        rw [tsum_eq_single (X n ω)]
        · simp
        · intro y hy
          exact ite_eq_right (fun hEq => hy hEq.symm)
      · simp [hn]
    _ = returnTimeCount T ω := by
      simp only [returnTimeCount]

/-- Source-facing form of the total-mass identity in `rec-mux-inv` (i).
The explicit `IsFirstReturnTime` contract identifies the supplied time with
`T*_x = inf {n ≥ 1 | X_n = x}` as defined in the course. -/
theorem tsum_meanVisitsBeforeFirstReturn_eq_expectedFirstReturnDuration
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E]
    (P : Measure Ω) (X : ℕ → Ω → E) (x : E) (T : Ω → Option ℕ)
    (hFirstReturn : IsFirstReturnTime X x T)
    (hBeforeMeas : ∀ n, MeasurableSet {ω | beforeReturnTime T n ω})
    (hX : ∀ n, Measurable (X n)) :
    (∑' y : E, meanVisitsBeforeReturn P X T y) =
      expectedReturnDuration P T := by
  have _hSourceContract := hFirstReturn
  exact tsum_meanVisitsBeforeReturn_eq_expectedReturnDuration P X T hBeforeMeas hX

end ProSto.Markov
