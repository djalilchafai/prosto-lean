import ProSto.Poisson.CountableExponentialClockSectionDensity

/-!
# Summing countable winner events

Source: the final sentences of the proof of `exp-compet`,
`ch-poisson.tex`, lines 1853–1867. This module sums the disjoint strict-winner
events and their joint tails over the countable index set `ℕ`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

/-- The event that clock `z` is strictly smaller than every other clock. -/
def countableStrictWinnerEvent (V : ℕ → Ω → ℝ) (z : ℕ) : Set Ω :=
  {ω | ∀ j, j ≠ z → V z ω < V j ω}

/-- The event that clock `z` is the strict winner and is at least `t`. -/
def countableWinnerTailEvent (V : ℕ → Ω → ℝ) (z : ℕ) (t : ℝ) : Set Ω :=
  {ω | t ≤ V z ω ∧ ω ∈ countableStrictWinnerEvent V z}

/-- Strict winner events are pairwise disjoint. -/
theorem countableStrictWinnerEvents_pairwise_disjoint
    {Ω : Type*} (V : ℕ → Ω → ℝ) :
    Pairwise (Function.onFun Disjoint (countableStrictWinnerEvent V)) := by
  intro z z' hne
  change Disjoint (countableStrictWinnerEvent V z)
    (countableStrictWinnerEvent V z')
  rw [Set.disjoint_left]
  intro ω hz hz'
  have hlt : V z ω < V z' ω := hz z' (Ne.symm hne)
  have hgt : V z' ω < V z ω := hz' z hne
  exact (lt_asymm hlt hgt).elim

/-- Measurability of the event specifying one strict winner. -/
theorem measurableSet_countableStrictWinnerEvent
    {Ω : Type*} [MeasurableSpace Ω] (V : ℕ → Ω → ℝ)
    (hMeas : ∀ i, Measurable (V i)) (z : ℕ) :
    MeasurableSet (countableStrictWinnerEvent V z) := by
  rw [countableStrictWinnerEvent, Set.setOf_forall]
  exact MeasurableSet.iInter fun j => by
    by_cases hj : j = z
    · simp [hj]
    · simpa [hj] using measurableSet_lt (hMeas z) (hMeas j)

/-- Almost surely, each exponential clock is nonnegative. -/
theorem countable_clocks_nonnegative_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P) :
    ∀ i, 0 ≤ᵐ[P] V i := by
  intro i
  exact exponential_law_nonnegative_ae P (V i) (rates i) (hLaw i)

/-- The probability of a strict winner event is its normalized rate. The
nonnegativity of the winning clock is removed using the exponential law. -/
theorem countable_strict_winner_event_probability
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P)
    (z : ℕ) :
    P (countableStrictWinnerEvent V z) =
      ENNReal.ofReal (rates z / ∑' i, rates i) := by
  have hNonneg := countable_clocks_nonnegative_ae P rates V hLaw z
  have hEvent :
      P (countableStrictWinnerEvent V z) =
        P {ω | 0 ≤ V z ω ∧ ω ∈ countableStrictWinnerEvent V z} := by
    apply measure_congr
    filter_upwards [hNonneg] with ω hω
    have hω' : 0 ≤ V z ω := by simpa using hω
    simp [hω']
  rw [hEvent]
  simpa [countableStrictWinnerEvent, Real.exp_zero] using
    (countable_clock_winner_joint_formula P rates V hRates hRatesSummable
      hLaw hMeas hIndep z 0 le_rfl)

/-- The rate fractions over the full countable family sum to one. -/
theorem countable_exponential_rate_fractions_sum
    (rates : ℕ → ℝ) (hRates : ∀ i, 0 < rates i)
    (hSummable : Summable rates) :
    ∑' i, ENNReal.ofReal (rates i / ∑' j, rates j) = 1 := by
  let total : ℝ := ∑' j, rates j
  have htotal : 0 < total := by
    dsimp [total]
    exact hSummable.tsum_pos (fun i => (hRates i).le) 0 (hRates 0)
  have hratioSummable : Summable (fun i => rates i / total) :=
    hSummable.div_const total
  have hratioNonneg (i : ℕ) : 0 ≤ rates i / total :=
    div_nonneg (hRates i).le htotal.le
  calc
    ∑' i, ENNReal.ofReal (rates i / ∑' j, rates j) =
        ENNReal.ofReal (∑' i, rates i / total) := by
          dsimp [total]
          symm
          exact ENNReal.ofReal_tsum_of_nonneg hratioNonneg hratioSummable
    _ = 1 := by
          rw [tsum_div_const]
          dsimp [total]
          rw [div_self (ne_of_gt htotal)]
          simp

/-- The union of the pairwise disjoint strict-winner events has probability
one. Consequently, almost surely there exists a unique strict winner. -/
theorem countable_strict_winner_union_probability_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P) :
    P (⋃ z, countableStrictWinnerEvent V z) = 1 := by
  have hdisj := countableStrictWinnerEvents_pairwise_disjoint V
  have hsets : ∀ z, MeasurableSet (countableStrictWinnerEvent V z) :=
    fun z => measurableSet_countableStrictWinnerEvent V hMeas z
  rw [measure_iUnion hdisj hsets]
  calc
    ∑' z, P (countableStrictWinnerEvent V z) =
        ∑' z, ENNReal.ofReal (rates z / ∑' i, rates i) := by
          congr 1
          funext z
          exact countable_strict_winner_event_probability P rates V hRates
            hRatesSummable hLaw hMeas hIndep z
    _ = 1 := countable_exponential_rate_fractions_sum rates hRates hRatesSummable

/-- Almost surely there exists a strict winner; pairwise disjointness above
ensures this winner is unique. -/
theorem countable_strict_winner_exists_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P) :
    ∀ᵐ ω ∂P, ∃ z, ω ∈ countableStrictWinnerEvent V z := by
  have hprob := countable_strict_winner_union_probability_one P rates V
    hRates hRatesSummable hLaw hMeas hIndep
  have hmeas : MeasurableSet (⋃ z, countableStrictWinnerEvent V z) :=
    MeasurableSet.iUnion fun z => measurableSet_countableStrictWinnerEvent V hMeas z
  apply ae_iff.mpr
  have hnot : P {ω | ¬ ∃ z, ω ∈ countableStrictWinnerEvent V z} = 0 := by
    have hset : {ω | ¬ ∃ z, ω ∈ countableStrictWinnerEvent V z} =
        (⋃ z, countableStrictWinnerEvent V z)ᶜ := by
      ext ω
      simp
    rw [hset, measure_compl hmeas (measure_ne_top P _), measure_univ, hprob]
    simp
  exact hnot

/-- The union of the joint tail events is the event that some strict winner
exists whose clock is at least `t`. -/
def countableWinningClockTailEvent (V : ℕ → Ω → ℝ) (t : ℝ) : Set Ω :=
  ⋃ z, countableWinnerTailEvent V z t

/-- A strict winner is unique. -/
theorem countableStrictWinner_unique
    {Ω : Type*} (V : ℕ → Ω → ℝ) (ω : Ω) (z z' : ℕ)
    (hz : ω ∈ countableStrictWinnerEvent V z)
    (hz' : ω ∈ countableStrictWinnerEvent V z') : z = z' := by
  by_contra hne
  have hlt : V z ω < V z' ω := hz z' (Ne.symm hne)
  have hgt : V z' ω < V z ω := hz' z hne
  exact (lt_asymm hlt hgt).elim

/-- Summing the joint tail probabilities gives the exponential tail of the
union of strict-winner events. Identifying this union event with a tail event
for a separately defined global infimum remains to be proved. -/
theorem countable_winning_clock_tail_probability
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P)
    (t : ℝ) (ht : 0 ≤ t) :
    P (countableWinningClockTailEvent V t) =
      ENNReal.ofReal (Real.exp (-(∑' i, rates i) * t)) := by
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun z => countableWinnerTailEvent V z t)) := by
    intro z z' hne
    change Disjoint (countableWinnerTailEvent V z t)
      (countableWinnerTailEvent V z' t)
    rw [Set.disjoint_left]
    intro ω hz hz'
    have hlt : V z ω < V z' ω := hz.2 z' (Ne.symm hne)
    have hgt : V z' ω < V z ω := hz'.2 z hne
    exact (lt_asymm hlt hgt).elim
  have hsets : ∀ z, MeasurableSet (countableWinnerTailEvent V z t) := by
    intro z
    exact (measurableSet_le measurable_const (hMeas z)).inter
      (measurableSet_countableStrictWinnerEvent V hMeas z)
  rw [countableWinningClockTailEvent, measure_iUnion hdisj hsets]
  let total : ℝ := ∑' i, rates i
  have htotal : 0 < total := by
    dsimp [total]
    exact hRatesSummable.tsum_pos (fun i => (hRates i).le) 0 (hRates 0)
  have hratioSummable : Summable (fun z => rates z / total) :=
    hRatesSummable.div_const total
  have htermsSummable : Summable (fun z =>
      Real.exp (-total * t) * (rates z / total)) :=
    hratioSummable.mul_left _
  have htermsNonneg (z : ℕ) :
      0 ≤ Real.exp (-total * t) * (rates z / total) :=
    mul_nonneg (Real.exp_nonneg _) (div_nonneg (hRates z).le htotal.le)
  calc
    ∑' z, P (countableWinnerTailEvent V z t) =
        ∑' z, ENNReal.ofReal
          (Real.exp (-total * t) * (rates z / total)) := by
            congr 1
            funext z
            simpa [countableWinnerTailEvent, countableStrictWinnerEvent,
              total] using countable_clock_winner_joint_formula P rates V
                hRates hRatesSummable hLaw hMeas hIndep z t ht
    _ = ENNReal.ofReal (∑' z,
          Real.exp (-total * t) * (rates z / total)) := by
            symm
            exact ENNReal.ofReal_tsum_of_nonneg htermsNonneg htermsSummable
    _ = ENNReal.ofReal (Real.exp (-total * t) *
          ∑' z, rates z / total) := by
            congr 1
            exact hratioSummable.tsum_mul_left _
    _ = ENNReal.ofReal (Real.exp (-total * t)) := by
            congr 2
            rw [tsum_div_const]
            dsimp [total]
            rw [div_self (ne_of_gt htotal)]
            simp
    _ = ENNReal.ofReal (Real.exp (-(∑' i, rates i) * t)) := by
            rfl

end ProSto.Poisson
