import ProSto.Poisson.PoissonBusParadoxClock
import ProSto.Poisson.SourcePoissonActualResidualIid

/-! Archived mathematical clauses1131–1139: the actual shifted clock is
V_t,E_(N_t+2),... (source one-indexing), and its iid exponential law follows
from the accepted weak-Markov construction on the original sample space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
namespace ProSto.Poisson

def poissonBusResidualSequence (t : ℝ≥0) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j=0 then poissonBusForward t w else w (sourcePoissonCount w t+j)

theorem poissonBus_residual_eq_actual (t : ℝ≥0) (w : ℕ → ℝ) :
    poissonBusResidualSequence t w=sourcePoissonResidualAt t w := by
  funext j
  by_cases hj : j=0
  · subst j
    simpa [poissonBusResidualSequence] using poissonBus_forward_eq_residual t w
  · simp [poissonBusResidualSequence,sourcePoissonResidualAt,sourcePoissonResidual,hj]

theorem poissonBus_residual_sequence_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) :
    HasLaw (fun ω => poissonBusResidualSequence t (fun i => E i ω)) (sourcePoissonWaitLaw rate) P := by
  simp_rw [poissonBus_residual_eq_actual]
  exact sourcePoisson_iid_residual_law P E hE rate hr hlaw hind t

theorem poissonBus_residual_coordinates_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) (j : ℕ) :
    HasLaw (fun ω => poissonBusResidualSequence t (fun i => E i ω) j) (expMeasure rate) P :=
  (sourcePoissonWaitLaw_coordinate_law rate hr j).comp
    (poissonBus_residual_sequence_hasLaw P E hE rate hr hlaw hind t)

theorem poissonBus_residual_independent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) :
    iIndepFun (fun j ω => poissonBusResidualSequence t (fun i => E i ω) j) P := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map₀'
    (fun j => (poissonBus_residual_coordinates_hasLaw P E hE rate hr hlaw hind t j).aemeasurable)).mpr
  simp_rw [(poissonBus_residual_coordinates_hasLaw P E hE rate hr hlaw hind t _).map_eq]
  exact (poissonBus_residual_sequence_hasLaw P E hE rate hr hlaw hind t).map_eq

theorem poissonBus_residual_independent_past
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) :
    IndepFun (fun ω => poissonBusResidualSequence t (fun i => E i ω)) (sourcePoissonIidPast E t) P := by
  simp_rw [poissonBus_residual_eq_actual]
  exact sourcePoisson_iid_residual_independent_past P E hE rate hr hlaw hind t

theorem poissonBus_fixed_interval_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : ℕ → Ω → ℝ)
    (rate : ℝ) (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (n : ℕ) :
    HasLaw (fun ω => sourcePoissonArrival (fun i => E i ω) (n+1)-
      sourcePoissonArrival (fun i => E i ω) n) (expMeasure rate) P := by
  apply (hlaw n).congr
  exact Eventually.of_forall (fun ω => by
    change sourcePoissonArrival (fun i => E i ω) (n+1)-sourcePoissonArrival (fun i => E i ω) n=E n ω
    rw [sourcePoissonArrival_succ]
    ring)

theorem poissonBus_actual_shifted_count
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      sourcePoissonCount (poissonBusResidualSequence t (fun i => E i ω)) s=
        sourcePoissonCount (fun i => E i ω) (t+s)-sourcePoissonCount (fun i => E i ω) t := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
  intro s
  rw [poissonBus_residual_eq_actual]
  exact sourcePoissonResidual_count_shift _ t s t.prop s.prop hw.1 hw.2

end ProSto.Poisson
