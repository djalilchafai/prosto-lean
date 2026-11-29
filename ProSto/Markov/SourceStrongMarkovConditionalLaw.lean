import ProSto.Markov.SourceMarkovStoppedSpace

/-!
# The original strong Markov conditional law and full F_T independence

Source: `ch-markov.tex:prop-mark`, 592–651. Starting only with the original
primitive source process, the stopping time for its actual natural filtration,
and a positive finite-endpoint conditioning mass, derive the conditional
shifted chain and independence of the entire future-path sigma algebra from
F_T. The input does not contain a path law, suffix representation, or any
weak/strong Markov target contract. T need not be finite under the original
law: finite support of the conditioned measure was proved separately.
-/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Under finite-endpoint conditioning the shifted path has the actual
canonical source law started at x. The original primitive conditional rule is
used to derive the underlying law before the stopped-section theorem applies. -/
theorem sourceMarkovConditionedMeasure_shift_law (S : SourceMarkovProcess Ω E)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T)
    (x : E) (hpos : S.measure (sourceMarkovEndpointEvent S T x) ≠ 0) :
    Measure.map (sourceMarkovStoppedShift S T x) (sourceMarkovConditionedMeasure S T x) =
      (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure := by
  let := S.probability
  have hShift := measurable_generalPathRandomTimeShift S.trajectory
    (sourceMarkovProcess_coordinate_measurable S) T hT x
  have h := generalProcess_strongMarkov_shiftedPathLaw S.trajectory S.measurable_trajectory
    (sourceMarkovProcess_coordinate_measurable S) S.measure S.initialLaw S.initialLaw_sum
    S.transition S.transition_row_sum S.initial_atom S.markov_conditional x x T hT hpos
  change (S.measure (sourceMarkovEndpointEvent S T x))⁻¹ •
    Measure.map (sourceMarkovStoppedShift S T x)
      (S.measure.restrict (sourceMarkovEndpointEvent S T x)) =
    (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure at h
  change Measure.map (sourceMarkovStoppedShift S T x)
    ((S.measure (sourceMarkovEndpointEvent S T x))⁻¹ •
      S.measure.restrict (sourceMarkovEndpointEvent S T x)) = _
  rw [Measure.map_smul _ hShift.aemeasurable]
  exact h

/-- The shifted process really satisfies the original chain definition under
the conditional probability measure; its primitive Markov condition is
transferred from the derived actual path law rather than assumed. -/
def sourceMarkovProcess_conditionedShift (S : SourceMarkovProcess Ω E)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T)
    (x : E) (hpos : S.measure (sourceMarkovEndpointEvent S T x) ≠ 0) :
    SourceMarkovProcess Ω E :=
  sourceMarkovProcess_of_trajectory_law (sourceMarkovConditionedMeasure S T x)
    (sourceMarkovConditionedMeasure_probability S T x hpos)
    (sourceMarkovStoppedShift S T x)
    (measurable_generalPathRandomTimeShift S.trajectory
      (sourceMarkovProcess_coordinate_measurable S) T hT x)
    (canonicalSourceLawFrom S.transition S.transition_row_sum x)
    (sourceMarkovConditionedMeasure_shift_law S T hT x hpos)

/-- The source's literal CM(E,δ_x,P) assertion, with actual sample space Ω
and the endpoint-conditioned measure. -/
theorem sourceMarkovConditionedMeasure_shift_is_chain (S : SourceMarkovProcess Ω E)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T)
    (x : E) (hpos : S.measure (sourceMarkovEndpointEvent S T x) ≠ 0) :
    ∃ R : SourceMarkovProcess Ω E,
      R.measure = sourceMarkovConditionedMeasure S T x ∧
      R.trajectory = sourceMarkovStoppedShift S T x ∧
      R.initialLaw = constructCmPointInitialLaw x ∧ R.transition = S.transition := by
  exact ⟨sourceMarkovProcess_conditionedShift S T hT x hpos, rfl, rfl, rfl, rfl⟩

/-- The entire future path sigma algebra is independent of the exact stopped
natural sigma algebra F_T under the source conditional measure. This extends
the earlier real-variable independence formulation to the full sigma algebra
by applying it to indicators of arbitrary stopped-past events. -/
theorem sourceMarkovConditionedMeasure_future_indep_stopped (S : SourceMarkovProcess Ω E)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T)
    (x : E) (hpos : S.measure (sourceMarkovEndpointEvent S T x) ≠ 0) :
    Indep (MeasurableSpace.comap (sourceMarkovStoppedShift S T x) MeasurableSpace.pi)
      hT.measurableSpace (sourceMarkovConditionedMeasure S T x) := by
  classical
  let := S.probability
  rw [Indep_iff]
  intro B A hB hA
  rw [MeasurableSpace.measurableSet_comap] at hB
  obtain ⟨C, hC, rfl⟩ := hB
  let Z : Ω → ℝ := A.indicator (fun _ => 1)
  have hZ : Measurable[hT.measurableSpace] Z := measurable_const.indicator hA
  have hIndep := generalProcess_stoppedShift_indepFun S.trajectory S.measurable_trajectory
    (sourceMarkovProcess_coordinate_measurable S) S.measure S.initialLaw S.initialLaw_sum
    S.transition S.transition_row_sum S.initial_atom S.markov_conditional x x T hT hpos Z hZ
  have hpreimage : Z ⁻¹' ({1} : Set ℝ) = A := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [Z, Set.indicator, hω]
  have h := (indepFun_iff_measure_inter_preimage_eq_mul).mp hIndep C {1} hC (measurableSet_singleton 1)
  rw [hpreimage] at h
  exact h

/-- The exact event formula in prop-mark, expressed with conditional
probability μ(·|T<∞,X_T=x), for every F_T event and every cylinder-measurable
future event. -/
theorem sourceMarkovConditionedMeasure_event_factorization (S : SourceMarkovProcess Ω E)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T)
    (x : E) (hpos : S.measure (sourceMarkovEndpointEvent S T x) ≠ 0)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (C : Set (ℕ → E)) (hC : MeasurableSet C) :
    sourceMarkovConditionedMeasure S T x ((sourceMarkovStoppedShift S T x) ⁻¹' C ∩ A) =
      (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure C *
        sourceMarkovConditionedMeasure S T x A := by
  have hIndep := sourceMarkovConditionedMeasure_future_indep_stopped S T hT x hpos
  have hFuture : MeasurableSet[MeasurableSpace.comap
      (sourceMarkovStoppedShift S T x) MeasurableSpace.pi]
      ((sourceMarkovStoppedShift S T x) ⁻¹' C) :=
    (comap_measurable (sourceMarkovStoppedShift S T x)) hC
  have h := (Indep_iff _ _ _).mp hIndep _ A hFuture hA
  have hShift := measurable_generalPathRandomTimeShift S.trajectory
    (sourceMarkovProcess_coordinate_measurable S) T hT x
  have hLaw := congrArg (fun ρ : Measure (ℕ → E) => ρ C)
    (sourceMarkovConditionedMeasure_shift_law S T hT x hpos)
  rw [Measure.map_apply hShift hC] at hLaw
  rw [hLaw] at h
  exact h

end ProSto.Markov
