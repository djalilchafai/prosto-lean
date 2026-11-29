import ProSto.Markov.SourceStrongMarkovComplete
import Mathlib.Probability.ConditionalProbability

/-! The strong Markov formulas of `ch-markov.tex`, lines 591–617, with event
conditioning and a finite witness for the random time. The formulas hold for
every measurable version of the future that agrees with the original path at
finite times, regardless of its value when the stopping time is infinite. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace ProSto.Markov

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- The conditioning event written with the finite time that observes the state. -/
def finiteStoppingEndpoint (S : SourceMarkovProcess Ω E) (T : Ω → WithTop ℕ) (x : E) : Set Ω :=
  {ω | ∃ t : ℕ, T ω = t ∧ S.trajectory ω t = x}

/-- A version of the full shifted process where the source defines it. -/
def agreesAtFiniteStoppingTimes (S : SourceMarkovProcess Ω E) (T : Ω → WithTop ℕ)
    (Y : Ω → ℕ → E) : Prop :=
  ∀ ω (t : ℕ), T ω = t → Y ω = fun n => S.trajectory ω (t + n)

private theorem endpoint_eq (S : SourceMarkovProcess Ω E) (T : Ω → WithTop ℕ) (x : E) :
    sourceMarkovEndpointEvent S T x = finiteStoppingEndpoint S T x := by
  ext ω
  simp [sourceMarkovEndpointEvent, generalPathStoppedAtEndpoint, generalPathFiniteStoppedEndpoint,
    finiteStoppingEndpoint]

private theorem cond_eq (S : SourceMarkovProcess Ω E) (T : Ω → WithTop ℕ) (x : E) :
    S.measure[|finiteStoppingEndpoint S T x] = sourceMarkovConditionedMeasure S T x := by
  rw [← endpoint_eq]
  rfl

variable [Countable E] [MeasurableSingletonClass E]
variable (S : SourceMarkovProcess Ω E) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T) (x : E)

omit [Countable E] [MeasurableSingletonClass E] in
private theorem finite_shift_eq (ω : Ω) (t : ℕ) (ht : T ω = t) :
    sourceMarkovStoppedShift S T x ω = fun n => S.trajectory ω (t + n) := by
  funext n
  simp [sourceMarkovStoppedShift, generalPathRandomTimeShift, ht]

include hT x in
theorem finiteStoppingFuture_exists :
    ∃ Y : Ω → ℕ → E, Measurable Y ∧ agreesAtFiniteStoppingTimes S T Y := by
  refine ⟨sourceMarkovStoppedShift S T x, measurable_generalPathRandomTimeShift _
    (sourceMarkovProcess_coordinate_measurable S) T hT x, ?_⟩
  exact finite_shift_eq S T x

include hT in
private theorem finiteStoppingFuture_ae (Y : Ω → ℕ → E) (hY : agreesAtFiniteStoppingTimes S T Y) :
    Y =ᵐ[sourceMarkovConditionedMeasure S T x] sourceMarkovStoppedShift S T x := by
  filter_upwards [sourceMarkovConditionedMeasure_finite_endpoint_ae S T hT x] with ω hw
  cases ht : T ω with
  | top => exact (hw.1 ht).elim
  | coe t => exact (hY ω t ht).trans (finite_shift_eq S T x ω t ht).symm

/-- Under conditioning on the finite endpoint, the original-space future is
a chain started at x, with kernel P and independent of the full stopped past. -/
theorem strongMarkov_finiteEndpoint_chain
    (hpos : S.measure (finiteStoppingEndpoint S T x) ≠ 0)
    (Y : Ω → ℕ → E) (hYm : Measurable Y) (hY : agreesAtFiniteStoppingTimes S T Y) :
    (∃ R : SourceMarkovProcess Ω E, R.trajectory = Y ∧ R.measure = S.measure[|finiteStoppingEndpoint S T x] ∧
      R.initialLaw = constructCmPointInitialLaw x ∧ R.transition = S.transition) ∧
    Measure.map Y S.measure[|finiteStoppingEndpoint S T x] =
      (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure ∧
    Indep (MeasurableSpace.comap Y MeasurableSpace.pi) hT.measurableSpace
      S.measure[|finiteStoppingEndpoint S T x] := by
  rw [cond_eq]
  rw [← endpoint_eq] at hpos
  have heq := finiteStoppingFuture_ae S T hT x Y hY
  have hLaw := (Measure.map_congr heq).trans (sourceMarkovConditionedMeasure_shift_law S T hT x hpos)
  refine ⟨⟨sourceMarkovProcess_of_trajectory_law _ (sourceMarkovConditionedMeasure_probability S T x hpos)
    Y hYm _ hLaw, rfl, rfl, rfl, rfl⟩, hLaw, ?_⟩
  have hI := sourceMarkovConditionedMeasure_future_indep_stopped S T hT x hpos
  have hId : @IndepFun _ _ _ _ MeasurableSpace.pi hT.measurableSpace (sourceMarkovStoppedShift S T x)
      id (sourceMarkovConditionedMeasure S T x) := by
    change Indep _ (MeasurableSpace.comap id hT.measurableSpace) _
    simpa only [MeasurableSpace.comap_id] using hI
  have hId' := hId.congr heq.symm (Filter.EventuallyEq.rfl (f := id))
  change Indep _ (MeasurableSpace.comap id hT.measurableSpace) _ at hId'
  simpa only [MeasurableSpace.comap_id] using hId'

/-- The event formula uses a finite-time witness on the left, so it refers
only to coordinates of the original path. -/
theorem strongMarkov_finiteEndpoint_event
    (hpos : S.measure (finiteStoppingEndpoint S T x) ≠ 0)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (C : Set (ℕ → E)) (hC : MeasurableSet C) :
    S.measure[|finiteStoppingEndpoint S T x]
      ({ω | ∃ t : ℕ, T ω = t ∧ (fun n => S.trajectory ω (t + n)) ∈ C} ∩ A) =
      (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure C *
        S.measure[|finiteStoppingEndpoint S T x] A := by
  rw [cond_eq]
  rw [← endpoint_eq] at hpos
  refine (measure_congr ?_).trans
    (sourceMarkovConditionedMeasure_event_factorization S T hT x hpos A hA C hC)
  filter_upwards [sourceMarkovConditionedMeasure_finite_endpoint_ae S T hT x] with ω hw
  cases ht : T ω with
  | top => exact (hw.1 ht).elim
  | coe t => simp [ht, finite_shift_eq S T x ω t ht]

/-- The expectation of a nonnegative real test is interpreted in the extended
nonnegative reals, allowing infinite expectation. -/
theorem strongMarkov_finiteEndpoint_nonnegative
    (hpos : S.measure (finiteStoppingEndpoint S T x) ≠ 0)
    (Y : Ω → ℕ → E) (hY : agreesAtFiniteStoppingTimes S T Y)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (f : (ℕ → E) → ℝ) (hf : Measurable f) (hfn : ∀ z, 0 ≤ f z) :
    (∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (f (Y ω))) ω ∂S.measure[|finiteStoppingEndpoint S T x]) =
      (∫⁻ z, ENNReal.ofReal (f z) ∂(canonicalSourceLawFrom S.transition S.transition_row_sum x).measure) *
        S.measure[|finiteStoppingEndpoint S T x] A := by
  rw [cond_eq]
  rw [← endpoint_eq] at hpos
  refine (lintegral_congr_ae ?_).trans
    (sourceMarkovConditionedMeasure_nonnegative_real S T hT x hpos A hA f hf hfn)
  filter_upwards [finiteStoppingFuture_ae S T hT x Y hY] with ω hw
  by_cases hω : ω ∈ A <;> simp [hω, hw]

/-- The bounded real-valued product identity on the original sample space. -/
theorem strongMarkov_finiteEndpoint_bounded
    (hpos : S.measure (finiteStoppingEndpoint S T x) ≠ 0)
    (Y : Ω → ℕ → E) (hY : agreesAtFiniteStoppingTimes S T Y)
    (Z : Ω → ℝ) (hZ : Measurable[hT.measurableSpace] Z)
    (hZb : ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖Z ω‖ ≤ M)
    (f : (ℕ → E) → ℝ) (hf : Measurable f) (hfb : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖f z‖ ≤ M) :
    (∫ ω, f (Y ω) * Z ω ∂S.measure[|finiteStoppingEndpoint S T x]) =
      (∫ z, f z ∂(canonicalSourceLawFrom S.transition S.transition_row_sum x).measure) *
        (∫ ω, Z ω ∂S.measure[|finiteStoppingEndpoint S T x]) := by
  rw [cond_eq]
  rw [← endpoint_eq] at hpos
  refine (integral_congr_ae ?_).trans
    (sourceMarkovConditionedMeasure_bounded_product S T hT x hpos Z hZ hZb f hf hfb)
  filter_upwards [finiteStoppingFuture_ae S T hT x Y hY] with ω hw
  rw [hw]

end ProSto.Markov
