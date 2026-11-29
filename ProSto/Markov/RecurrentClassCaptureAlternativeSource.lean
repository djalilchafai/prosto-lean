import ProSto.Markov.ClosedSetAbsorbingSource
import ProSto.Markov.SourceMarkovGHOriginalSpace
import ProSto.Markov.SourceMarkovProcessLawTransfer

/-! Precise structural reading of the modal source clause ch-markov.tex:919–920.
A path is captured when it enters a recurrent state at a finite index and
thereafter stays in that state's class. Almost surely, hitting a recurrent
state is exactly such capture. Otherwise all visited states are transient.
No positive or probability-one capture assertion is made. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- Actual finite entrance into a recurrent class followed by permanent
residence. Entrance at time0 is allowed; absence of entrance gives false,
without totalizing an infinite time to a natural index. -/
def sourcePathCapturedByRecurrentClass
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w=1) (ω : ℕ → E) : Prop :=
  ∃ n : ℕ,sourceStateRecurrent K hK (ω n) ∧
    ∀ m : ℕ,ω (n+m)∈sourceCommunicationClass K (ω n)

/-- Capture is an actual measurable trajectory event on the countable state
space; its permanent-residence condition is a countable intersection. -/
theorem measurableSet_sourcePathCapturedByRecurrentClass_source
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w=1) :
    MeasurableSet {ω : ℕ → E | sourcePathCapturedByRecurrentClass K hK ω} := by
  simp only [sourcePathCapturedByRecurrentClass,Set.setOf_exists,Set.setOf_and,Set.setOf_forall]
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.inter
  · change MeasurableSet ((fun ω : ℕ → E => ω n) ⁻¹' {x | sourceStateRecurrent K hK x})
    exact (Set.to_countable _).measurableSet.preimage (measurable_pi_apply n)
  · apply MeasurableSet.iInter
    intro m
    change MeasurableSet ((fun ω : ℕ → E => (ω n,ω (n+m))) ⁻¹'
      {p : E×E | sourceKernelCommunicates K p.1 p.2})
    exact (Set.to_countable _).measurableSet.preimage
      ((measurable_pi_apply n).prodMk (measurable_pi_apply (n+m)))

private theorem recurrentClass_absorbs_after_entry_ae
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) :
    ∀ᵐ ω ∂S.measure,∀ n : ℕ,
      sourceStateRecurrent S.transition S.transition_row_sum (S.trajectory ω n) →
      ∀ m : ℕ,S.trajectory ω (n+m)∈sourceCommunicationClass S.transition (S.trajectory ω n) := by
  have ha (y : E) : ∀ᵐ ω ∂S.measure,
      sourceStateRecurrent S.transition S.transition_row_sum y →
      ∀ n m : ℕ,S.trajectory ω n∈sourceCommunicationClass S.transition y →
        S.trajectory ω (n+m)∈sourceCommunicationClass S.transition y := by
    by_cases hy : sourceStateRecurrent S.transition S.transition_row_sum y
    · have hc := sourceRecurrentClass_closed S.transition S.transition_row_sum y hy
      filter_upwards [sourceMarkov_closedSet_absorbing_source S
        (sourceCommunicationClass S.transition y) hc] with ω hω _
      exact hω
    · exact ae_of_all _ (fun _ h => (hy h).elim)
  filter_upwards [ae_all_iff.mpr ha] with ω hω
  intro n hn m
  exact hω (S.trajectory ω n) hn n m
    (sourceKernelCommunicates_refl S.transition (S.trajectory ω n))

/-- The source's capture possibility has this precise AE structural meaning:
ever hitting a recurrent state is permanent recurrent-class capture, and
absence of capture leaves only transient states along the actual trajectory.
The initial law and original sample space are arbitrary. -/
theorem sourceMarkov_capture_alternative_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) :
    ∀ᵐ ω ∂S.measure,
      (sourcePathCapturedByRecurrentClass S.transition S.transition_row_sum (S.trajectory ω) ↔
        ∃ n : ℕ,sourceStateRecurrent S.transition S.transition_row_sum (S.trajectory ω n)) ∧
      (sourcePathCapturedByRecurrentClass S.transition S.transition_row_sum (S.trajectory ω) ∨
        ∀ n : ℕ,sourceStateTransient S.transition S.transition_row_sum (S.trajectory ω n)) := by
  filter_upwards [recurrentClass_absorbs_after_entry_ae S] with ω ha
  have he : sourcePathCapturedByRecurrentClass S.transition S.transition_row_sum (S.trajectory ω) ↔
      ∃ n : ℕ,sourceStateRecurrent S.transition S.transition_row_sum (S.trajectory ω n) := by
    constructor
    · rintro ⟨n,hn,hm⟩
      exact ⟨n,hn⟩
    · rintro ⟨n,hn⟩
      exact ⟨n,hn,ha n hn⟩
  refine ⟨he,?_⟩
  by_cases hh : ∃ n : ℕ,sourceStateRecurrent S.transition S.transition_row_sum (S.trajectory ω n)
  · exact Or.inl (he.mpr hh)
  · right
    intro n
    apply (sourceStateTransient_iff_not_recurrent _ _ _).mpr
    exact fun hn => hh ⟨n,hn⟩

/-- Actual capture probability equals actual recurrent-state hitting
probability. The equality assigns no universal value to that probability. -/
theorem sourceMarkov_capture_probability_eq_recurrentHit_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) :
    S.measure {ω | sourcePathCapturedByRecurrentClass S.transition S.transition_row_sum (S.trajectory ω)} =
      S.measure {ω | ∃ n : ℕ,sourceStateRecurrent S.transition S.transition_row_sum (S.trajectory ω n)} := by
  apply measure_congr
  filter_upwards [sourceMarkov_capture_alternative_source S] with ω hω
  exact propext hω.1

/-- The same actual-path alternatives for any canonical stochastic chain and
starting state. No recurrence or transience assumption on that start is needed. -/
theorem canonical_capture_alternative_source
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w=1) (start : E) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK start).measure,
      (sourcePathCapturedByRecurrentClass K hK ω ↔ ∃ n : ℕ,sourceStateRecurrent K hK (ω n)) ∧
      (sourcePathCapturedByRecurrentClass K hK ω ∨ ∀ n : ℕ,sourceStateTransient K hK (ω n)) := by
  let ν : E → ℝ≥0∞ := fun z => if z=start then 1 else 0
  have hν : ∑' z,ν z=1 := by simp [ν]
  let S := sourceMarkovProcess_from_initial_kernel ν hν K hK
  have hm : S.measure=(canonicalSourceLawFrom K hK start).measure := by
    have h := sourceMarkov_pointStart_pathLaw S K hK start rfl rfl
    change S.measure.map id=(canonicalSourceLawFrom K hK start).measure at h
    simpa only [Measure.map_id] using h
  have h := sourceMarkov_capture_alternative_source S
  change ∀ᵐ ω ∂S.measure,
      (sourcePathCapturedByRecurrentClass K hK ω ↔ ∃ n : ℕ,sourceStateRecurrent K hK (ω n)) ∧
      (sourcePathCapturedByRecurrentClass K hK ω ∨ ∀ n : ℕ,sourceStateTransient K hK (ω n)) at h
  rwa [hm] at h

end ProSto.Markov
