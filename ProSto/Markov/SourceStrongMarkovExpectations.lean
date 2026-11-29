import ProSto.Markov.SourceStrongMarkovConditionalLaw
import Mathlib.Probability.ConditionalExpectation

/-!
# Exact source test-function and conditional-expectation forms

Source: `ch-markov.tex:prop-mark`, positive tests and bounded past/future
products, 605–625. These statements use the actual endpoint-conditioned
measure, the exact natural stopped sigma algebra F_T, and arbitrary Ω.
Infinite nonnegative expectations are represented in ENNReal. Bounded real
functions give the course's ordinary conditional product expectation and,
additionally, the literal conditional expectation on F_T.
-/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The source nonnegative expectation formula under endpoint conditioning,
in the direct indicator-A form. Infinite expectations and null A are allowed. -/
theorem sourceMarkovConditionedMeasure_lintegral_indicator (S : SourceMarkovProcess Ω E)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T)
    (x : E) (hpos : S.measure (sourceMarkovEndpointEvent S T x) ≠ 0)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (f : (ℕ → E) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, A.indicator (fun ω => f (sourceMarkovStoppedShift S T x ω)) ω
      ∂sourceMarkovConditionedMeasure S T x) =
      (∫⁻ z, f z ∂(canonicalSourceLawFrom S.transition S.transition_row_sum x).measure) *
        sourceMarkovConditionedMeasure S T x A := by
  let := S.probability
  let H := sourceMarkovEndpointEvent S T x
  let HA := generalPathStoppedAtEndpoint S.trajectory T A x
  have hAAmbient : MeasurableSet A := hT.measurableSpace_le _ hA
  have hHA : HA = A ∩ H := by
    ext ω
    simp [HA, H, generalPathStoppedAtEndpoint]
  have h := generalProcess_strongMarkov_stoppedEvent_lintegral S.trajectory S.measurable_trajectory
    (sourceMarkovProcess_coordinate_measurable S) S.measure S.initialLaw S.initialLaw_sum
    S.transition S.transition_row_sum S.initial_atom S.markov_conditional x x T hT A hA hpos f hf
  change (S.measure H)⁻¹ * (∫⁻ ω, f (sourceMarkovStoppedShift S T x ω) ∂S.measure.restrict HA) =
    (S.measure HA / S.measure H) *
      (∫⁻ z, f z ∂(canonicalSourceLawFrom S.transition S.transition_row_sum x).measure) at h
  have hleft : (∫⁻ ω, A.indicator (fun ω => f (sourceMarkovStoppedShift S T x ω)) ω
      ∂sourceMarkovConditionedMeasure S T x) =
      (S.measure H)⁻¹ * ∫⁻ ω, f (sourceMarkovStoppedShift S T x ω) ∂S.measure.restrict HA := by
    change (∫⁻ ω, A.indicator (fun ω => f (sourceMarkovStoppedShift S T x ω)) ω
      ∂((S.measure H)⁻¹ • S.measure.restrict H)) = _
    rw [lintegral_smul_measure, lintegral_indicator hAAmbient, Measure.restrict_restrict hAAmbient, ← hHA]
    rfl
  have hpast : sourceMarkovConditionedMeasure S T x A = S.measure HA / S.measure H := by
    change ((S.measure H)⁻¹ • S.measure.restrict H) A = _
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hAAmbient, ← hHA]
    exact mul_comm _ _
  rw [hleft, h, hpast, mul_comm]

/-- The source positive real test-function statement. The lower integral
encodes its possibly infinite positive expectation; nonnegativity ensures
ofReal represents f itself rather than its positive part. -/
theorem sourceMarkovConditionedMeasure_nonnegative_real (S : SourceMarkovProcess Ω E)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T)
    (x : E) (hpos : S.measure (sourceMarkovEndpointEvent S T x) ≠ 0)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (f : (ℕ → E) → ℝ) (hf : Measurable f) (_hnonneg : ∀ z, 0 ≤ f z) :
    (∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (f (sourceMarkovStoppedShift S T x ω))) ω
      ∂sourceMarkovConditionedMeasure S T x) =
      (∫⁻ z, ENNReal.ofReal (f z) ∂(canonicalSourceLawFrom S.transition S.transition_row_sum x).measure) *
        sourceMarkovConditionedMeasure S T x A := by
  exact sourceMarkovConditionedMeasure_lintegral_indicator S T hT x hpos A hA
    (fun z => ENNReal.ofReal (f z)) hf.ennreal_ofReal

/-- The source bounded real future/past product formula, with the exact
F_T-measurable past variable and the actual conditional probability measure. -/
theorem sourceMarkovConditionedMeasure_bounded_product (S : SourceMarkovProcess Ω E)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T)
    (x : E) (hpos : S.measure (sourceMarkovEndpointEvent S T x) ≠ 0)
    (Z : Ω → ℝ) (hZ : Measurable[hT.measurableSpace] Z)
    (hZbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖Z ω‖ ≤ M)
    (f : (ℕ → E) → ℝ) (hf : Measurable f)
    (hfbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖f z‖ ≤ M) :
    (∫ ω, f (sourceMarkovStoppedShift S T x ω) * Z ω ∂sourceMarkovConditionedMeasure S T x) =
      (∫ z, f z ∂(canonicalSourceLawFrom S.transition S.transition_row_sum x).measure) *
        (∫ ω, Z ω ∂sourceMarkovConditionedMeasure S T x) := by
  let := S.probability
  exact generalProcess_stoppedShift_integral_product S.trajectory S.measurable_trajectory
    (sourceMarkovProcess_coordinate_measurable S) S.measure S.initialLaw S.initialLaw_sum
    S.transition S.transition_row_sum S.initial_atom S.markov_conditional x x T hT hpos
    Z hZ hZbound f hf hfbound

/-- Literal conditional expectation on the entire stopped natural sigma
algebra, with boundedness used to prove ordinary integrability. This also
makes the conditional-expectation reading of the source factorization exact. -/
theorem sourceMarkovConditionedMeasure_condExp_future (S : SourceMarkovProcess Ω E)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T)
    (x : E) (hpos : S.measure (sourceMarkovEndpointEvent S T x) ≠ 0)
    (f : (ℕ → E) → ℝ) (hf : Measurable f)
    (hfbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖f z‖ ≤ M) :
    Integrable (fun ω => f (sourceMarkovStoppedShift S T x ω)) (sourceMarkovConditionedMeasure S T x) ∧
      (sourceMarkovConditionedMeasure S T x)[fun ω => f (sourceMarkovStoppedShift S T x ω) | hT.measurableSpace] =ᵐ[
        sourceMarkovConditionedMeasure S T x]
        (fun _ => ∫ z, f z ∂(canonicalSourceLawFrom S.transition S.transition_row_sum x).measure) := by
  let := sourceMarkovConditionedMeasure_probability S T x hpos
  have hShift := measurable_generalPathRandomTimeShift S.trajectory
    (sourceMarkovProcess_coordinate_measurable S) T hT x
  have hmeasFuture : StronglyMeasurable[MeasurableSpace.comap
      (sourceMarkovStoppedShift S T x) MeasurableSpace.pi]
      (fun ω => f (sourceMarkovStoppedShift S T x ω)) :=
    (hf.comp (comap_measurable (sourceMarkovStoppedShift S T x))).stronglyMeasurable
  have hIndep := sourceMarkovConditionedMeasure_future_indep_stopped S T hT x hpos
  have hcond := condExp_indep_eq hShift.comap_le hT.measurableSpace_le hmeasFuture hIndep
  have hintegral : (∫ ω, f (sourceMarkovStoppedShift S T x ω) ∂sourceMarkovConditionedMeasure S T x) =
      ∫ z, f z ∂(canonicalSourceLawFrom S.transition S.transition_row_sum x).measure := by
    calc
      (∫ ω, f (sourceMarkovStoppedShift S T x ω) ∂sourceMarkovConditionedMeasure S T x) =
          ∫ z, f z ∂Measure.map (sourceMarkovStoppedShift S T x) (sourceMarkovConditionedMeasure S T x) :=
        (integral_map hShift.aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by rw [sourceMarkovConditionedMeasure_shift_law S T hT x hpos]
  refine ⟨?_, ?_⟩
  · obtain ⟨M, _, hM⟩ := hfbound
    apply Integrable.mono' (integrable_const M) (hf.comp hShift).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => hM _)
  · simpa only [hintegral] using hcond

end ProSto.Markov
