import ProSto.Markov.SourceStrongMarkovComplete

/-!
# The source weak Markov property, with the actual F_m

Source: `ch-markov.tex`, weak Markov formulas 560–590 and 627–632. The source
says these are the strong formulas at the constant stopping time m. Here that
specialization is performed explicitly: the stopped sigma algebra is proved
to be the original natural F_m, the endpoint becomes {X_m=x}, and the shift
is exactly n↦X_(m+n). No weak-Markov target condition or path-law identity is
assumed.
-/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

abbrev sourceMarkovTimeShift (S : SourceMarkovProcess Ω E) (m : ℕ) : Ω → ℕ → E :=
  fun ω n => S.trajectory ω (m + n)

def sourceMarkovStateConditionedMeasure (S : SourceMarkovProcess Ω E) (m : ℕ) (x : E) : Measure Ω :=
  (S.measure {ω | S.trajectory ω m = x})⁻¹ • S.measure.restrict {ω | S.trajectory ω m = x}

omit [Countable E] [MeasurableSingletonClass E] in
/-- The constant-time endpoint is the original source conditioning atom. -/
theorem sourceMarkovEndpointEvent_const (S : SourceMarkovProcess Ω E) (m : ℕ) (x : E) :
    sourceMarkovEndpointEvent S (fun _ => (m : WithTop ℕ)) x = {ω | S.trajectory ω m = x} := by
  ext ω
  simp [sourceMarkovEndpointEvent, generalPathStoppedAtEndpoint, generalPathFiniteStoppedEndpoint]

omit [Countable E] [MeasurableSingletonClass E] in
/-- The totalized stopped shift agrees pointwise with the actual time shift
at a deterministic finite time. -/
theorem sourceMarkovStoppedShift_const (S : SourceMarkovProcess Ω E) (m : ℕ) (x : E) :
    sourceMarkovStoppedShift S (fun _ => (m : WithTop ℕ)) x = sourceMarkovTimeShift S m := rfl

omit [Countable E] [MeasurableSingletonClass E] in
/-- Constant-time conditioning is exactly conditioning on X_m=x. -/
theorem sourceMarkovConditionedMeasure_const (S : SourceMarkovProcess Ω E) (m : ℕ) (x : E) :
    sourceMarkovConditionedMeasure S (fun _ => (m : WithTop ℕ)) x =
      sourceMarkovStateConditionedMeasure S m x := by
  unfold sourceMarkovConditionedMeasure generalPathEndpointConditionedMeasure sourceMarkovStateConditionedMeasure
  rw [sourceMarkovEndpointEvent_const]

/-- All original weak-Markov conclusions, on arbitrary Ω and using exactly
F_m and the conditional measure given X_m=x. The actual shifted process is
CM(E,δ_x,P), independent of F_m; the event, positive test and bounded-product
formulas are all included. -/
theorem sourceMarkov_weakMarkov (S : SourceMarkovProcess Ω E) (m : ℕ) (x : E)
    (hpos : S.measure {ω | S.trajectory ω m = x} ≠ 0) :
    IsProbabilityMeasure (sourceMarkovStateConditionedMeasure S m x) ∧
    (∃ R : SourceMarkovProcess Ω E,
      R.measure = sourceMarkovStateConditionedMeasure S m x ∧ R.trajectory = sourceMarkovTimeShift S m ∧
      R.initialLaw = constructCmPointInitialLaw x ∧ R.transition = S.transition) ∧
    (Measure.map (sourceMarkovTimeShift S m) (sourceMarkovStateConditionedMeasure S m x) =
      (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure) ∧
    Indep (MeasurableSpace.comap (sourceMarkovTimeShift S m) MeasurableSpace.pi)
      (sourceMarkovProcessFiltration S m) (sourceMarkovStateConditionedMeasure S m x) ∧
    (∀ A : Set Ω, MeasurableSet[sourceMarkovProcessFiltration S m] A →
      ∀ C : Set (ℕ → E), MeasurableSet C →
        sourceMarkovStateConditionedMeasure S m x ((sourceMarkovTimeShift S m) ⁻¹' C ∩ A) =
          (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure C *
            sourceMarkovStateConditionedMeasure S m x A) ∧
    (∀ A : Set Ω, MeasurableSet[sourceMarkovProcessFiltration S m] A →
      ∀ f : (ℕ → E) → ℝ≥0∞, Measurable f →
        (∫⁻ ω, A.indicator (fun ω => f (sourceMarkovTimeShift S m ω)) ω
          ∂sourceMarkovStateConditionedMeasure S m x) =
          (∫⁻ z, f z ∂(canonicalSourceLawFrom S.transition S.transition_row_sum x).measure) *
            sourceMarkovStateConditionedMeasure S m x A) ∧
    (∀ Z : Ω → ℝ, Measurable[sourceMarkovProcessFiltration S m] Z →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖Z ω‖ ≤ M) →
      ∀ f : (ℕ → E) → ℝ, Measurable f →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖f z‖ ≤ M) →
        (∫ ω, f (sourceMarkovTimeShift S m ω) * Z ω ∂sourceMarkovStateConditionedMeasure S m x) =
          (∫ z, f z ∂(canonicalSourceLawFrom S.transition S.transition_row_sum x).measure) *
            (∫ ω, Z ω ∂sourceMarkovStateConditionedMeasure S m x)) := by
  let hT := isStoppingTime_const (sourceMarkovProcessFiltration S) m
  have hpositive : S.measure (sourceMarkovEndpointEvent S (fun _ => (m : WithTop ℕ)) x) ≠ 0 := by
    simpa only [sourceMarkovEndpointEvent_const] using hpos
  have h := sourceMarkov_prop_mark S (fun _ => (m : WithTop ℕ)) hT x hpositive
  have hFT : hT.measurableSpace = sourceMarkovProcessFiltration S m :=
    IsStoppingTime.measurableSpace_const (sourceMarkovProcessFiltration S) m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sourceMarkovConditionedMeasure_const] using h.1
  · simpa only [sourceMarkovStoppedShift_const, sourceMarkovConditionedMeasure_const] using h.2.1
  · simpa only [sourceMarkovStoppedShift_const, sourceMarkovConditionedMeasure_const] using h.2.2.1
  · simpa only [sourceMarkovStoppedShift_const, sourceMarkovConditionedMeasure_const, hFT] using h.2.2.2.1
  · intro A hA C hC
    have hAstop : MeasurableSet[hT.measurableSpace] A := hFT.symm ▸ hA
    simpa only [sourceMarkovStoppedShift_const, sourceMarkovConditionedMeasure_const] using
      h.2.2.2.2.1 A hAstop C hC
  · intro A hA f hf
    have hAstop : MeasurableSet[hT.measurableSpace] A := hFT.symm ▸ hA
    simpa only [sourceMarkovStoppedShift_const, sourceMarkovConditionedMeasure_const] using
      h.2.2.2.2.2.1 A hAstop f hf
  · intro Z hZ hZbound f hf hfbound
    have hZstop : Measurable[hT.measurableSpace] Z := hFT.symm ▸ hZ
    simpa only [sourceMarkovStoppedShift_const, sourceMarkovConditionedMeasure_const] using
      h.2.2.2.2.2.2 Z hZstop hZbound f hf hfbound

/-- The literal conditional-expectation form at deterministic time, on the
original F_m, with boundedness guaranteeing ordinary integrability. -/
theorem sourceMarkov_weak_condExp_future (S : SourceMarkovProcess Ω E) (m : ℕ) (x : E)
    (hpos : S.measure {ω | S.trajectory ω m = x} ≠ 0)
    (f : (ℕ → E) → ℝ) (hf : Measurable f)
    (hfbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖f z‖ ≤ M) :
    Integrable (fun ω => f (sourceMarkovTimeShift S m ω)) (sourceMarkovStateConditionedMeasure S m x) ∧
      (sourceMarkovStateConditionedMeasure S m x)[fun ω => f (sourceMarkovTimeShift S m ω) |
        sourceMarkovProcessFiltration S m] =ᵐ[sourceMarkovStateConditionedMeasure S m x]
        (fun _ => ∫ z, f z ∂(canonicalSourceLawFrom S.transition S.transition_row_sum x).measure) := by
  let hT := isStoppingTime_const (sourceMarkovProcessFiltration S) m
  have hpositive : S.measure (sourceMarkovEndpointEvent S (fun _ => (m : WithTop ℕ)) x) ≠ 0 := by
    simpa only [sourceMarkovEndpointEvent_const] using hpos
  have h := sourceMarkovConditionedMeasure_condExp_future S (fun _ => (m : WithTop ℕ)) hT x hpositive f hf hfbound
  have hFT : hT.measurableSpace = sourceMarkovProcessFiltration S m :=
    IsStoppingTime.measurableSpace_const (sourceMarkovProcessFiltration S) m
  simpa only [sourceMarkovStoppedShift_const, sourceMarkovConditionedMeasure_const, hFT] using h

/-- The source's positive real test-function formula at deterministic time,
with possibly infinite nonnegative expectation. -/
theorem sourceMarkov_weak_nonnegative_real (S : SourceMarkovProcess Ω E) (m : ℕ) (x : E)
    (hpos : S.measure {ω | S.trajectory ω m = x} ≠ 0)
    (A : Set Ω) (hA : MeasurableSet[sourceMarkovProcessFiltration S m] A)
    (f : (ℕ → E) → ℝ) (hf : Measurable f) (hnonneg : ∀ z, 0 ≤ f z) :
    (∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (f (sourceMarkovTimeShift S m ω))) ω
      ∂sourceMarkovStateConditionedMeasure S m x) =
      (∫⁻ z, ENNReal.ofReal (f z) ∂(canonicalSourceLawFrom S.transition S.transition_row_sum x).measure) *
        sourceMarkovStateConditionedMeasure S m x A := by
  let hT := isStoppingTime_const (sourceMarkovProcessFiltration S) m
  have hpositive : S.measure (sourceMarkovEndpointEvent S (fun _ => (m : WithTop ℕ)) x) ≠ 0 := by
    simpa only [sourceMarkovEndpointEvent_const] using hpos
  have hFT : hT.measurableSpace = sourceMarkovProcessFiltration S m :=
    IsStoppingTime.measurableSpace_const (sourceMarkovProcessFiltration S) m
  have hAstop : MeasurableSet[hT.measurableSpace] A := hFT.symm ▸ hA
  have h := sourceMarkovConditionedMeasure_nonnegative_real S (fun _ => (m : WithTop ℕ)) hT
    x hpositive A hAstop f hf hnonneg
  simpa only [sourceMarkovStoppedShift_const, sourceMarkovConditionedMeasure_const] using h

end ProSto.Markov
