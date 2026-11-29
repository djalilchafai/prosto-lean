import ProSto.Markov.SourceRecurrentClassesClosed
import ProSto.Markov.SourceMarkovGHOriginalSpace

/-! Exact source sentence ch-markov.tex:913–914: an absorbing state's
recurrence class consists only of that state. Absorbing means the singleton
is closed in the source's actual positive-set-exit sense. Both recurrence
and singleton communication class are conclusions, not input contracts. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- A source absorbing singleton is itself a recurrent communication class.
Only stochasticity and literal actual-exit closedness are assumed. -/
theorem canonical_absorbing_singleton_recurrentClass_source
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w=1) (x : E)
    (habs : sourceKernelClassClosed K hK {x}) :
    sourceStateRecurrent K hK x ∧ sourceCommunicationClass K x={x} := by
  have hzero : (canonicalSourceLawFrom K hK x).measure
      {ω | ∃ n : ℕ, 0<n ∧ ω n≠x}=0 := by
    simpa only [sourcePositiveSetHit_lt_top_iff, Set.mem_compl_iff,
      Set.mem_singleton_iff] using habs x (Set.mem_singleton x)
  have hfirst : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,ω 1=x := by
    rw [ae_iff]
    apply measure_mono_null _ hzero
    intro ω hω
    exact ⟨1,by omega,hω⟩
  have hrec : sourceStateRecurrent K hK x := by
    apply (sourceStateRecurrent_iff_actual_return K hK x).mpr
    filter_upwards [hfirst] with ω hω
    exact ⟨1,by omega,hω⟩
  refine ⟨hrec,?_⟩
  ext y
  change sourceKernelCommunicates K x y ↔ y=x
  constructor
  · intro hcomm
    by_contra hne
    rcases hcomm with heq|⟨hxy,hyx⟩
    · exact hne heq.symm
    · obtain ⟨n,hn,hpos⟩ := hxy
      have hatom : (canonicalSourceLawFrom K hK x).measure {ω | ω n=y}=0 := by
        apply measure_mono_null _ hzero
        intro ω hω
        have hω' : ω n=y := hω
        exact ⟨n,hn,fun hh => hne (hω'.symm.trans hh)⟩
      rw [canonicalSourceLawFrom_marginal K hK] at hatom
      rw [hatom] at hpos
      exact lt_irrefl _ hpos
  · intro hy
    subst y
    exact sourceKernelCommunicates_refl K x

/-- The same statement for an arbitrary original primitive source chain
under P^x. Its actual positive-exit event has probability zero; its actual
positive self-return event then has probability one, and the literal kernel
communication class is the singleton. -/
theorem sourceMarkov_absorbing_singleton_recurrentClass_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) (x : E)
    (hstart : S.initialLaw = fun z => if z=x then 1 else 0)
    (habs : S.measure {ω | ∃ n : ℕ, 0<n ∧ S.trajectory ω n≠x}=0) :
    S.measure {ω | ∃ n : ℕ, 0<n ∧ S.trajectory ω n=x}=1 ∧
      sourceCommunicationClass S.transition x={x} := by
  have hclosed : sourceKernelClassClosed S.transition S.transition_row_sum {x} := by
    intro z hz
    have hzx : z=x := hz
    subst z
    rw [← sourceMarkov_pointStart_pathLaw S S.transition S.transition_row_sum x hstart rfl,
      Measure.map_apply S.measurable_trajectory
        (measurableSet_sourcePositiveSetHit_finite ({x}ᶜ))]
    have he : S.trajectory ⁻¹' {ω | sourcePositiveSetHit ({x}ᶜ) ω<⊤} =
        {ω | ∃ n : ℕ, 0<n ∧ S.trajectory ω n≠x} := by
      ext ω
      simp [sourcePositiveSetHit_lt_top_iff]
    rw [he]
    exact habs
  have hc := canonical_absorbing_singleton_recurrentClass_source
    S.transition S.transition_row_sum x hclosed
  refine ⟨?_,hc.2⟩
  have hp := sourceMarkov_positiveHit_probability S S.transition S.transition_row_sum x hstart rfl x
  change S.measure {ω | ∃ n : ℕ, 0<n ∧ S.trajectory ω n=x} = _ at hp
  exact hp.trans hc.1

end ProSto.Markov
