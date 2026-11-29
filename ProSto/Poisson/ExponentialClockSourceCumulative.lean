import ProSto.Poisson.ExponentialClockSourceZeroOne

/-!
# Cumulative-sum form of the exponential-clock zero–one law

Source: `ch-poisson.tex:exp-loi-0-1`, lines 287–333. The zero–one theorem
for the extended total is stated here also as summability of the real clock
sequence and divergence of its cumulative real sums. Countable AE
nonnegativity comes from the actual exponential laws. The independent
product-Laplace proof is inherited from the source endpoint, not replaced
by a general zero–one or random-series theorem.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Poisson

/-- Extended sums and real summability agree for nonnegative real terms. -/
theorem exponentialClock_nonnegative_total_finite_iff_summable
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    (∑' n, ENNReal.ofReal (a n)) < ∞ ↔ Summable a := by
  let b : ℕ → ℝ≥0 := fun n => ⟨a n, ha n⟩
  change (∑' n, ENNReal.ofReal (b n : ℝ)) < ∞ ↔ Summable (fun n => (b n : ℝ))
  simpa only [ENNReal.ofReal_coe_nnreal, lt_top_iff_ne_top] using
    (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := b))

/-- The original laws and independence give both real summability and
cumulative-sum divergence iff statements. -/
theorem exponentialClock_source_cumulative_zero_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Ω → ℝ) (rate : ℕ → ℝ) (hrate : ∀ n, 0 < rate n)
    (hLaw : ∀ n, HasLaw (E n) (expMeasure (rate n)) μ)
    (hIndep : iIndepFun E μ) :
    (Summable (fun n => 1 / rate n) ↔ (∀ᵐ ω ∂μ, Summable (fun n => E n ω))) ∧
    (¬ Summable (fun n => 1 / rate n) ↔
      (∀ᵐ ω ∂μ, Tendsto (fun n => ∑ i ∈ Finset.range n, E i ω) atTop atTop)) := by
  obtain ⟨hFiniteIff, hInfiniteIff, _hMeanIff, _hZero, _hOne⟩ :=
    exponentialClock_source_zero_one μ E rate hrate hLaw hIndep
  have hPos := exponential_clocks_nonnegative_ae μ E rate hLaw
  constructor
  · constructor
    · intro hSum
      filter_upwards [hFiniteIff.mp hSum, hPos] with ω hω hpos
      exact (exponentialClock_nonnegative_total_finite_iff_summable _ hpos).mp hω
    · intro hSumAE
      apply hFiniteIff.mpr
      filter_upwards [hSumAE, hPos] with ω hω hpos
      exact (exponentialClock_nonnegative_total_finite_iff_summable _ hpos).mpr hω
  · constructor
    · intro hNot
      filter_upwards [hInfiniteIff.mp hNot, hPos] with ω hω hpos
      have hNonsum : ¬ Summable (fun n => E n ω) := by
        intro hSum
        have hFinite := (exponentialClock_nonnegative_total_finite_iff_summable _ hpos).mpr hSum
        exact hFinite.ne hω
      exact (not_summable_iff_tendsto_nat_atTop_of_nonneg hpos).mp hNonsum
    · intro hDiverges
      apply hInfiniteIff.mpr
      filter_upwards [hDiverges, hPos] with ω hω hpos
      have hNot := (not_summable_iff_tendsto_nat_atTop_of_nonneg hpos).mpr hω
      have hFiniteIff := exponentialClock_nonnegative_total_finite_iff_summable _ hpos
      simpa only [not_lt, top_le_iff, exponentialClockTotal] using hFiniteIff.not.mpr hNot

/-- The finite-mean implication for real clock series still needs no
independence, as the source explicitly stresses. -/
theorem exponentialClock_source_summable_ae_without_independence
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Ω → ℝ) (rate : ℕ → ℝ) (hrate : ∀ n, 0 < rate n)
    (hLaw : ∀ n, HasLaw (E n) (expMeasure (rate n)) μ)
    (hSum : Summable (fun n => 1 / rate n)) :
    ∀ᵐ ω ∂μ, Summable (fun n => E n ω) := by
  have hFinite := exponentialClock_source_finite_ae_of_summable μ E rate hrate hLaw hSum
  filter_upwards [hFinite, exponential_clocks_nonnegative_ae μ E rate hLaw] with ω hω hpos
  exact (exponentialClock_nonnegative_total_finite_iff_summable _ hpos).mp hω

/-- Constant positive rates give the AE nonexplosion used to define the
source Poisson process: cumulative arrival times increase to infinity. -/
theorem exponentialClock_source_constant_rate_nonexplosion
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hrate : 0 < rate)
    (hLaw : ∀ n, HasLaw (E n) (expMeasure rate) μ)
    (hIndep : iIndepFun E μ) :
    ∀ᵐ ω ∂μ, Monotone (fun n => ∑ i ∈ Finset.range n, E i ω) ∧
      Tendsto (fun n => ∑ i ∈ Finset.range n, E i ω) atTop atTop := by
  have hNot : ¬ Summable (fun _ : ℕ => 1 / rate) := by
    intro hSum
    have hZero := hSum.tendsto_atTop_zero
    have hConst : Tendsto (fun _ : ℕ => 1 / rate) atTop (𝓝 (1 / rate)) := tendsto_const_nhds
    have hEq := tendsto_nhds_unique hZero hConst
    exact (one_div_pos.mpr hrate).ne' hEq.symm
  have hDiverges := (exponentialClock_source_cumulative_zero_one μ E (fun _ => rate)
    (fun _ => hrate) hLaw hIndep).2.mp hNot
  filter_upwards [hDiverges, exponential_clocks_nonnegative_ae μ E (fun _ => rate) hLaw]
    with ω hω hpos
  refine ⟨?_, hω⟩
  apply monotone_nat_of_le_succ
  intro n
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (hpos n)

end ProSto.Poisson
