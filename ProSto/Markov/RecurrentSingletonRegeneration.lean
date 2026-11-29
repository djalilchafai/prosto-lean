import ProSto.Markov.FiniteSetTraceAEFiniteness
import ProSto.Markov.SourceCommunicationRecurrence

/-! Source `ergoret`, ch-markov.tex:2177ff: recurrence, without a finite-mean
assumption, gives every actual successive singleton return and the fresh
canonical law independent of its stopped past. This is a regeneration stage,
not yet the frequency-limit endpoint. -/
open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- At an almost surely finite fixed-state endpoint, conditioning changes
neither the original measure nor its null sets. -/
theorem sourceMarkov_conditionedMeasure_eq_of_endpoint_ae
    (S : SourceMarkovProcess Ω E) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T) (x : E)
    (ha : ∀ᵐ ω ∂S.measure, ω ∈ sourceMarkovEndpointEvent S T x) :
    sourceMarkovConditionedMeasure S T x = S.measure := by
  letI := S.probability
  have hm : S.measure (sourceMarkovEndpointEvent S T x) = 1 :=
    (mem_ae_iff_prob_eq_one (sourceMarkovEndpointEvent_measurable S T hT x)).mp ha
  change (S.measure (sourceMarkovEndpointEvent S T x))⁻¹ •
    S.measure.restrict (sourceMarkovEndpointEvent S T x) = S.measure
  rw [hm, inv_one, one_smul, Measure.restrict_eq_self_of_ae_mem ha]

/-- Full fresh future law and independence from the exact stopped past, on
the original measure; no finite return expectation is required. -/
theorem sourceMarkov_regeneration_of_endpoint_ae
    (S : SourceMarkovProcess Ω E) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T) (x : E)
    (ha : ∀ᵐ ω ∂S.measure, ω ∈ sourceMarkovEndpointEvent S T x) :
    Measure.map (sourceMarkovStoppedShift S T x) S.measure =
      (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure ∧
    Indep (MeasurableSpace.comap (sourceMarkovStoppedShift S T x) MeasurableSpace.pi)
      hT.measurableSpace S.measure := by
  letI := S.probability
  have hm : S.measure (sourceMarkovEndpointEvent S T x) = 1 :=
    (mem_ae_iff_prob_eq_one (sourceMarkovEndpointEvent_measurable S T hT x)).mp ha
  have he := sourceMarkov_conditionedMeasure_eq_of_endpoint_ae S T hT x ha
  have hh := sourceMarkov_prop_mark S T hT x (by rw [hm]; exact one_ne_zero)
  rw [he] at hh
  exact ⟨hh.2.2.1, hh.2.2.2.1⟩

variable [DecidableEq E]

/-- Recurrence alone gives all actual successive singleton returns, including
null-recurrent chains whose positive return expectation is infinite. -/
theorem canonical_recurrent_successiveSingletonReturns_finite_ae
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure, ∀ k : ℕ,
      ∃ t, actualSuccessiveSetReturn {x} k ω = some t ∧ ω t = x := by
  let S := finiteSetCanonicalSourceProcess K hK x
  have hbase : ∀ᵐ ω ∂S.measure, ∃ t, actualFirstPositiveSetHit {x} ω = some t := by
    have hr := (sourceStateRecurrent_iff_actual_return K hK x).mp hrec
    filter_upwards [hr] with ω hω
    rw [actualFirstPositiveSetHit_singleton]
    exact (actualFirstReturn_isSome_iff x ω).mpr hω
  have hk (k : ℕ) : ∀ᵐ ω ∂S.measure,
      ∃ t, actualSuccessiveSetReturn {x} k ω = some t ∧ ω t = x := by
    induction k with
    | zero =>
      letI := S.probability
      have hz : ∀ᵐ ω ∂S.measure, ω 0 = x := by
        apply (mem_ae_iff_prob_eq_one ((measurableSet_singleton x).preimage (measurable_pi_apply 0))).mpr
        exact (canonicalSourceLawFrom K hK x).initial_atom x |>.trans
          (canonicalSourceLawFrom_initial_self K hK x)
      filter_upwards [hz] with ω hω
      exact ⟨0, actualSuccessiveSetReturn_zero {x} ω, hω⟩
    | succ k ih =>
      let T := actualSuccessiveSetReturnTime ({x} : Set E) k
      have hT : IsStoppingTime (sourceMarkovProcessFiltration S) T :=
        actualSuccessiveSetReturnTime_isStoppingTime {x} k
      have ha : ∀ᵐ ω ∂S.measure, ω ∈ sourceMarkovEndpointEvent S T x := by
        filter_upwards [ih] with ω hω
        obtain ⟨t, ht, hx⟩ := hω
        exact ⟨Set.mem_univ _, Set.mem_iUnion.mpr ⟨t, by simp [T, actualSuccessiveSetReturnTime, ht], hx⟩⟩
      have hmap := (sourceMarkov_regeneration_of_endpoint_ae S T hT x ha).1
      have hm : Measurable (sourceMarkovStoppedShift S T x) :=
        measurable_generalPathRandomTimeShift S.trajectory
          (sourceMarkovProcess_coordinate_measurable S) T hT x
      have hf : ∀ᵐ ω ∂S.measure,
          ∃ u, actualFirstPositiveSetHit {x} (sourceMarkovStoppedShift S T x ω) = some u := by
        have hbmap : ∀ᵐ η ∂Measure.map (sourceMarkovStoppedShift S T x) S.measure,
            ∃ u, actualFirstPositiveSetHit {x} η = some u := by
          rw [hmap]
          exact hbase
        exact ae_of_ae_map hm.aemeasurable hbmap
      filter_upwards [ih, hf] with ω hω hωnext
      obtain ⟨t, ht, hx⟩ := hω
      obtain ⟨u, hu⟩ := hωnext
      have he : sourceMarkovStoppedShift S T x ω = fun i => ω (t+i) := by
        funext i
        simp [sourceMarkovStoppedShift, generalPathRandomTimeShift, S,
          finiteSetCanonicalSourceProcess, T, actualSuccessiveSetReturnTime, ht]
      rw [he] at hu
      have hs := (actualFirstPositiveSetHit_eq_some_iff {x} (fun i => ω (t+i)) u).mp hu
      exact ⟨t+u, by simpa only [hu, Option.map_some] using
        actualSuccessiveSetReturn_step {x} k t ω ht, hs.2.1⟩
  exact ae_all_iff.mpr hk

/-- Every actual singleton return restarts at the original canonical law,
independently of everything known at that return. -/
theorem canonical_recurrent_singleton_regeneration
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (k : ℕ) :
    let S := finiteSetCanonicalSourceProcess K hK x
    let T := actualSuccessiveSetReturnTime ({x} : Set E) k
    Measure.map (sourceMarkovStoppedShift S T x) S.measure =
      (canonicalSourceLawFrom K hK x).measure ∧
    Indep (MeasurableSpace.comap (sourceMarkovStoppedShift S T x) MeasurableSpace.pi)
      (actualSuccessiveSetReturnTime_isStoppingTime {x} k).measurableSpace S.measure := by
  dsimp only
  apply sourceMarkov_regeneration_of_endpoint_ae (finiteSetCanonicalSourceProcess K hK x)
    (actualSuccessiveSetReturnTime ({x} : Set E) k)
    (actualSuccessiveSetReturnTime_isStoppingTime {x} k) x
  filter_upwards [canonical_recurrent_successiveSingletonReturns_finite_ae K hK x hrec] with ω hω
  obtain ⟨t, ht, hx⟩ := hω k
  exact ⟨Set.mem_univ _, Set.mem_iUnion.mpr ⟨t, by simp [actualSuccessiveSetReturnTime, ht], hx⟩⟩

end ProSto.Markov
