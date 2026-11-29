import ProSto.Poisson.ExponentialClockDivergenceLimit

/-!
# Original-premise zero–one theorem for cumulative exponential clocks

Source: `ch-poisson.tex:exp-loi-0-1`, lines 287–321. Course E₁ is Lean E 0.
Exponential laws give nonnegativity and means 1/rate. Tonelli/MCT computes
the total expected time without independence. Finite mean yields AE finite
total. Independence supplies the finite Laplace product; the existing source
product/sum estimates and monotone complement argument yield AE infinite
total in the divergent case. This module assembles those actual-law
arguments and their iff/probability conclusions; no Laplace/tail interface
or reciprocal-series equivalence is added as a premise.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Poisson

/-- The source expectation identity for the extended total, with no
summability or independence assumption. -/
theorem exponentialClock_source_total_expectation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℕ → Ω → ℝ) (rate : ℕ → ℝ) (hrate : ∀ n, 0 < rate n)
    (hLaw : ∀ n, HasLaw (E n) (expMeasure (rate n)) μ) :
    ∫⁻ ω, exponentialClockTotal E ω ∂μ = ∑' n, ENNReal.ofReal (1 / rate n) := by
  have hMeas (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (E n ω)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hLaw n).aemeasurable
  have hInt (n : ℕ) : Integrable (E n) μ :=
    (hLaw n).integrable (integrable_id_expMeasure (hrate n))
  have hMean (n : ℕ) : ∫ ω, E n ω ∂μ = 1 / rate n := by
    exact ((hLaw n).integral_comp (f := fun x : ℝ => x) (by fun_prop)).trans
      (integral_id_expMeasure (hrate n))
  have hTerm (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (E n ω) ∂μ =
      ENNReal.ofReal (1 / rate n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt n)
      (exponential_law_nonnegative_ae μ (E n) (rate n) (hLaw n)), hMean n]
  unfold exponentialClockTotal
  rw [lintegral_tsum hMeas]
  exact tsum_congr hTerm

/-- Nonnegative real reciprocal terms have finite extended sum exactly when
their real series is summable; no series comparison contract is assumed. -/
theorem exponentialClock_reciprocal_sum_finite_iff_summable
    (rate : ℕ → ℝ) (hrate : ∀ n, 0 < rate n) :
    (∑' n, ENNReal.ofReal (1 / rate n)) < ∞ ↔ Summable (fun n => 1 / rate n) := by
  let a : ℕ → ℝ≥0 := fun n => ⟨1 / rate n, (one_div_pos.mpr (hrate n)).le⟩
  have h := ENNReal.tsum_coe_ne_top_iff_summable_coe (f := a)
  change (∑' n, ENNReal.ofReal (a n : ℝ)) < ∞ ↔ Summable (fun n => (a n : ℝ))
  simpa only [ENNReal.ofReal_coe_nnreal, lt_top_iff_ne_top] using h

/-- The source finite-mean implication, as an AE statement; independence is
not a premise. -/
theorem exponentialClock_source_finite_ae_of_summable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Ω → ℝ) (rate : ℕ → ℝ) (hrate : ∀ n, 0 < rate n)
    (hLaw : ∀ n, HasLaw (E n) (expMeasure (rate n)) μ)
    (hSum : Summable (fun n => 1 / rate n)) :
    ∀ᵐ ω ∂μ, exponentialClockTotal E ω < ∞ := by
  have hMeas : AEMeasurable (exponentialClockTotal E) μ :=
    AEMeasurable.tsum fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hLaw n).aemeasurable
  have hExpectation : (∫⁻ ω, exponentialClockTotal E ω ∂μ) < ∞ := by
    rw [exponentialClock_source_total_expectation μ E rate hrate hLaw]
    exact (exponentialClock_reciprocal_sum_finite_iff_summable rate hrate).mpr hSum
  exact ae_lt_top' hMeas hExpectation.ne

/-- Both zero–one assertions of the source under their original hypotheses,
and the source corollary: divergence in mean iff AE divergence. -/
theorem exponentialClock_source_zero_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Ω → ℝ) (rate : ℕ → ℝ) (hrate : ∀ n, 0 < rate n)
    (hLaw : ∀ n, HasLaw (E n) (expMeasure (rate n)) μ)
    (hIndep : iIndepFun E μ) :
    ((Summable (fun n => 1 / rate n)) ↔
      (∀ᵐ ω ∂μ, exponentialClockTotal E ω < ∞)) ∧
    ((¬ Summable (fun n => 1 / rate n)) ↔
      (∀ᵐ ω ∂μ, exponentialClockTotal E ω = ∞)) ∧
    ((∫⁻ ω, exponentialClockTotal E ω ∂μ) = ∞ ↔
      (∀ᵐ ω ∂μ, exponentialClockTotal E ω = ∞)) ∧
    (Summable (fun n => 1 / rate n) → μ {ω | exponentialClockTotal E ω = ∞} = 0) ∧
    (¬ Summable (fun n => 1 / rate n) → μ {ω | exponentialClockTotal E ω = ∞} = 1) := by
  have hFinite := exponentialClock_source_finite_ae_of_summable μ E rate hrate hLaw
  have hInfinite := exponential_sum_infinite_ae_of_nonsummable_mean μ E rate hrate hLaw hIndep
  have hFiniteIff : Summable (fun n => 1 / rate n) ↔
      (∀ᵐ ω ∂μ, exponentialClockTotal E ω < ∞) := by
    constructor
    · exact hFinite
    · intro hF
      by_contra hNot
      obtain ⟨ω, hωF, hωI⟩ := (hF.and (hInfinite hNot)).exists
      exact hωF.ne hωI
  have hInfiniteIff : (¬ Summable (fun n => 1 / rate n)) ↔
      (∀ᵐ ω ∂μ, exponentialClockTotal E ω = ∞) := by
    constructor
    · exact hInfinite
    · intro hI hSum
      obtain ⟨ω, hωF, hωI⟩ := ((hFinite hSum).and hI).exists
      exact hωF.ne hωI
  refine ⟨hFiniteIff, hInfiniteIff, ?_, ?_, ?_⟩
  · rw [exponentialClock_source_total_expectation μ E rate hrate hLaw, ← hInfiniteIff]
    simpa only [not_lt, top_le_iff] using
      (exponentialClock_reciprocal_sum_finite_iff_summable rate hrate).not
  · intro hSum
    exact exponential_sum_finite_ae_of_summable_mean μ E rate hrate hLaw hSum
  · intro hNot
    have hSets : {ω | exponentialClockTotal E ω = ∞} =ᵐ[μ] Set.univ := by
      filter_upwards [hInfinite hNot] with ω hω
      simp [hω]
    rw [measure_congr hSets, measure_univ]

end ProSto.Poisson
