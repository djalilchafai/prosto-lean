import ProSto.Poisson.SourcePoissonArbitraryIidLaw

/-! The shifted PPS has actual iid exponential interarrival variables on the
original probability space. These variables are the source residual waits,
not an existence or future-iid contract. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Poisson

def sourcePoissonIidResidual {Ω : Type*} (E : ℕ → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℕ → ℝ :=
  sourcePoissonResidualAt s (fun i => E i ω)

theorem sourcePoisson_iid_residual_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (s : ℝ≥0) :
    HasLaw (sourcePoissonIidResidual E s) (sourcePoissonWaitLaw rate) P :=
  (sourcePoisson_residual_law rate hr s).fun_comp
    (sourcePoisson_iid_wait_sequence_law P E hE rate hr hlaw hind)

theorem sourcePoisson_iid_shift_eq_actual_residual
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (s : ℝ≥0) :
    sourcePoissonIidShift E s =ᵐ[P] (fun ω => sourcePoissonPath (sourcePoissonIidResidual E s ω)) := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
  funext t
  exact (sourcePoissonResidual_count_shift (fun i => E i ω) s t s.prop t.prop hw.1 hw.2).symm

/-- Independence at the level of the actual shifted exponential clock. -/
theorem sourcePoisson_iid_residual_independent_past
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (s : ℝ≥0) :
    IndepFun (sourcePoissonIidResidual E s) (sourcePoissonIidPast E s) P :=
  sourcePoisson_independent_pullback P (sourcePoissonWaitLaw rate)
    (fun ω i => E i ω) (measurable_pi_iff.mpr hE)
    (sourcePoisson_iid_wait_sequence_law P E hE rate hr hlaw hind).map_eq
    _ _ (measurable_sourcePoissonResidualAt s) (measurable_sourcePoissonPast s)
    (sourcePoisson_residual_independent_past rate hr s)

end ProSto.Poisson
