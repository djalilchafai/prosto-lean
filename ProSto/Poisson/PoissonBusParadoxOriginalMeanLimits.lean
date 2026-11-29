import ProSto.Poisson.PoissonBusParadoxExpectation
import ProSto.Poisson.PoissonBusParadoxMeanLimits

/-! The displayed limits concern the expectation of the actual interval on
the original Ω. In particular the zero-time limit uses the right-hand filter. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonBus_original_mean_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P)=poissonBusMean rate t :=
  (poissonBus_length_integrable_mean P E hE rate hr hlaw hind ⟨t,ht⟩).2

theorem poissonBus_original_mean_atTop
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    Tendsto (fun t : ℝ => ∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P)
      atTop (𝓝 (2/rate)) := by
  have he : (fun t : ℝ => ∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P)
      =ᶠ[atTop] poissonBusMean rate := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact poissonBus_original_mean_eq P E hE rate hr hlaw hind t ht
  exact (poissonBus_mean_atTop rate hr).congr' he.symm

theorem poissonBus_original_mean_at_zero_right
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    Tendsto (fun t : ℝ => ∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P)
      (𝓝[≥] (0:ℝ)) (𝓝 (1/rate)) := by
  have he : (fun t : ℝ => ∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P)
      =ᶠ[𝓝[≥] (0:ℝ)] poissonBusMean rate := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact poissonBus_original_mean_eq P E hE rate hr hlaw hind t ht
  exact ((poissonBus_mean_at_zero rate).mono_left nhdsWithin_le_nhds).congr' he.symm

theorem poissonBus_original_ratio_atTop
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    Tendsto (fun t : ℝ => (∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P)/(1/rate))
      atTop (𝓝 2) := by
  have he : (fun t : ℝ => (∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P)/(1/rate))
      =ᶠ[atTop] (fun t => poissonBusMean rate t/(1/rate)) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [poissonBus_original_mean_eq P E hE rate hr hlaw hind t ht]
  exact (poissonBus_ratio_atTop rate hr).congr' he.symm

theorem poissonBus_original_ratio_strictMonoOn
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    StrictMonoOn (fun t : ℝ => (∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P)/(1/rate))
      (Ici 0) := by
  intro s hs t ht hst
  dsimp only
  rw [poissonBus_original_mean_eq P E hE rate hr hlaw hind s hs,
    poissonBus_original_mean_eq P E hE rate hr hlaw hind t ht]
  exact poissonBus_ratio_strictMono rate hr hst

theorem poissonBus_original_mean_strict
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 < t) :
    1/rate < ∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P := by
  rw [poissonBus_original_mean_eq P E hE rate hr hlaw hind t ht.le]
  exact poissonBus_mean_strict rate t hr ht

end ProSto.Poisson
