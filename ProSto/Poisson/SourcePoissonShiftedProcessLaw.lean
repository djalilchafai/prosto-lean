import ProSto.Poisson.SourcePoissonFullResidualLaw

/-! Source `pps-markov-faible`: the actual shifted counting process has the
same whole-path law and is independent of the actual entire observed past.
The result comes from the actual residual waiting law, from the waiting construction. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Poisson

def sourcePoissonProcessLaw (rate : ℝ) : Measure (ℝ≥0 → ℕ) :=
  (sourcePoissonWaitLaw rate).map sourcePoissonPath

def sourcePoissonShiftedPath (s : ℝ≥0) (w : ℕ → ℝ) : ℝ≥0 → ℕ :=
  fun t => sourcePoissonCount w (s+t) - sourcePoissonCount w s

theorem measurable_sourcePoissonShiftedPath (s : ℝ≥0) :
    Measurable (sourcePoissonShiftedPath s) := by
  apply measurable_pi_iff.mpr
  intro t
  exact (measurable_sourcePoissonCount (s+t)).sub (measurable_sourcePoissonCount s)

/-- All-time equality follows on the common nonexplosion event, including
s=0, t=0 and deterministic times coinciding with an arrival. -/
theorem sourcePoisson_shifted_eq_residual_path (rate : ℝ) (hr : 0 < rate) (s : ℝ≥0) :
    (fun w => sourcePoissonPath (sourcePoissonResidualAt s w)) =ᵐ[sourcePoissonWaitLaw rate]
      sourcePoissonShiftedPath s := by
  filter_upwards [sourcePoissonWaitLaw_good_ae rate hr] with w hw
  funext t
  exact sourcePoissonResidual_count_shift w s t s.prop t.prop hw.1 hw.2

/-- The whole shifted process is a PPS constructed from iid exponential waits. -/
theorem sourcePoisson_shifted_process_law (rate : ℝ) (hr : 0 < rate) (s : ℝ≥0) :
    HasLaw (sourcePoissonShiftedPath s) (sourcePoissonProcessLaw rate) (sourcePoissonWaitLaw rate) := by
  have hpath : HasLaw sourcePoissonPath (sourcePoissonProcessLaw rate) (sourcePoissonWaitLaw rate) :=
    ⟨measurable_sourcePoissonPath.aemeasurable, rfl⟩
  exact (hpath.fun_comp (sourcePoisson_residual_law rate hr s)).congr
    (sourcePoisson_shifted_eq_residual_path rate hr s).symm

/-- Independence from the entire actual natural past, not only N_s or a grid. -/
theorem sourcePoisson_shifted_independent_past (rate : ℝ) (hr : 0 < rate) (s : ℝ≥0) :
    IndepFun (sourcePoissonShiftedPath s) (sourcePoissonPast s) (sourcePoissonWaitLaw rate) := by
  have h := (sourcePoisson_residual_independent_past rate hr s).comp
    measurable_sourcePoissonPath measurable_id
  exact h.congr (sourcePoisson_shifted_eq_residual_path rate hr s)
    (Filter.Eventually.of_forall (fun _ => rfl))

/-- The particular independence from the current count stated in the source. -/
theorem sourcePoisson_shifted_independent_count (rate : ℝ) (hr : 0 < rate) (s : ℝ≥0) :
    IndepFun (sourcePoissonShiftedPath s) (fun w => sourcePoissonCount w s) (sourcePoissonWaitLaw rate) := by
  exact (sourcePoisson_shifted_independent_past rate hr s).comp measurable_id
    (measurable_pi_apply (⟨s, le_rfl⟩ : {u : ℝ≥0 // u ≤ s}))

end ProSto.Poisson
