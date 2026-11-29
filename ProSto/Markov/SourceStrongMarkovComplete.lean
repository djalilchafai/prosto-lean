import ProSto.Markov.SourceStrongMarkovExpectations

/-!
# Original prop-mark: complete strong-Markov source endpoint

Source: `ch-markov.tex:prop-mark`, 592–651. This assembles the actual shifted
CM(E,δ_x,P), conditional law, independence from the entire F_T, the event
formula, all measurable nonnegative tests, and the bounded real future/past
product formula. Only the original chain data, natural-filtration stopping
time, and positive conditioning event are inputs. No global or AE finite-T
premise is imposed. The complementary zero-mass unnormalised statement is
also derived directly from the original inputs.
-/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The source stopped-slice sum and path-law extension, without conditioning
or a positive endpoint-mass premise. This covers null endpoint events too. -/
theorem sourceMarkov_unnormalized_stopped_image (S : SourceMarkovProcess Ω E)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T)
    (x : E) (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A) :
    Measure.map (sourceMarkovStoppedShift S T x)
      (S.measure.restrict (generalPathStoppedAtEndpoint S.trajectory T A x)) =
      S.measure (generalPathStoppedAtEndpoint S.trajectory T A x) •
        (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure := by
  let := S.probability
  exact generalPathStoppedShift_measure_eq S.trajectory
    (sourceMarkovProcess_coordinate_measurable S) S.measurable_trajectory S.measure
    (Measure.map S.trajectory S.measure) S.initialLaw S.initialLaw_sum S.transition S.transition_row_sum
    x x rfl (sourceMarkovProcess_map_eq_canonical S x) T hT A hA

omit [Countable E] [MeasurableSingletonClass E] in
/-- A null endpoint produces the zero normalized measure; it is deliberately
excluded from conditional-probability assertions by the source convention. -/
theorem sourceMarkovConditionedMeasure_zero_of_null_endpoint (S : SourceMarkovProcess Ω E)
    (T : Ω → WithTop ℕ) (x : E) (hzero : S.measure (sourceMarkovEndpointEvent S T x) = 0) :
    sourceMarkovConditionedMeasure S T x = 0 := by
  change (S.measure (sourceMarkovEndpointEvent S T x))⁻¹ •
    S.measure.restrict (sourceMarkovEndpointEvent S T x) = 0
  rw [Measure.restrict_eq_zero.mpr hzero, smul_zero]

/-- Every conclusion in the original strong-Markov theorem, on arbitrary Ω,
with the exact natural stopped sigma algebra and endpoint-conditioned law. -/
theorem sourceMarkov_prop_mark (S : SourceMarkovProcess Ω E)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T)
    (x : E) (hpos : S.measure (sourceMarkovEndpointEvent S T x) ≠ 0) :
    IsProbabilityMeasure (sourceMarkovConditionedMeasure S T x) ∧
    (∃ R : SourceMarkovProcess Ω E,
      R.measure = sourceMarkovConditionedMeasure S T x ∧ R.trajectory = sourceMarkovStoppedShift S T x ∧
      R.initialLaw = constructCmPointInitialLaw x ∧ R.transition = S.transition) ∧
    (Measure.map (sourceMarkovStoppedShift S T x) (sourceMarkovConditionedMeasure S T x) =
      (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure) ∧
    Indep (MeasurableSpace.comap (sourceMarkovStoppedShift S T x) MeasurableSpace.pi)
      hT.measurableSpace (sourceMarkovConditionedMeasure S T x) ∧
    (∀ A : Set Ω, MeasurableSet[hT.measurableSpace] A →
      ∀ C : Set (ℕ → E), MeasurableSet C →
        sourceMarkovConditionedMeasure S T x ((sourceMarkovStoppedShift S T x) ⁻¹' C ∩ A) =
          (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure C *
            sourceMarkovConditionedMeasure S T x A) ∧
    (∀ A : Set Ω, MeasurableSet[hT.measurableSpace] A →
      ∀ f : (ℕ → E) → ℝ≥0∞, Measurable f →
        (∫⁻ ω, A.indicator (fun ω => f (sourceMarkovStoppedShift S T x ω)) ω
          ∂sourceMarkovConditionedMeasure S T x) =
          (∫⁻ z, f z ∂(canonicalSourceLawFrom S.transition S.transition_row_sum x).measure) *
            sourceMarkovConditionedMeasure S T x A) ∧
    (∀ Z : Ω → ℝ, Measurable[hT.measurableSpace] Z →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖Z ω‖ ≤ M) →
      ∀ f : (ℕ → E) → ℝ, Measurable f →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖f z‖ ≤ M) →
        (∫ ω, f (sourceMarkovStoppedShift S T x ω) * Z ω ∂sourceMarkovConditionedMeasure S T x) =
          (∫ z, f z ∂(canonicalSourceLawFrom S.transition S.transition_row_sum x).measure) *
            (∫ ω, Z ω ∂sourceMarkovConditionedMeasure S T x)) := by
  exact ⟨sourceMarkovConditionedMeasure_probability S T x hpos,
    sourceMarkovConditionedMeasure_shift_is_chain S T hT x hpos,
    sourceMarkovConditionedMeasure_shift_law S T hT x hpos,
    sourceMarkovConditionedMeasure_future_indep_stopped S T hT x hpos,
    sourceMarkovConditionedMeasure_event_factorization S T hT x hpos,
    sourceMarkovConditionedMeasure_lintegral_indicator S T hT x hpos,
    sourceMarkovConditionedMeasure_bounded_product S T hT x hpos⟩

end ProSto.Markov
