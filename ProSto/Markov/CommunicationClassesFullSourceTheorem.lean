import ProSto.Markov.SourceRecurrentClassesClosed

/-! Full original three-clause communicating-class decomposition,
`ch-markov.tex:893–910`. Only the original countable stochastic kernel is
assumed. Recurrence refers to its actual canonical positive first return. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Every literal communication class has exactly one source nature. The
state indexing the class witnesses nonemptiness, even on a singleton with
no positive-time self-return. -/
theorem sourceCommunicationClass_homogeneous (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) :
    ((∀ y∈sourceCommunicationClass K x,sourceStateRecurrent K hK y) ∨
      (∀ y∈sourceCommunicationClass K x,sourceStateTransient K hK y)) ∧
    ¬((∀ y∈sourceCommunicationClass K x,sourceStateRecurrent K hK y) ∧
      (∀ y∈sourceCommunicationClass K x,sourceStateTransient K hK y)) := by
  constructor
  · by_cases hx : sourceStateRecurrent K hK x
    · left
      intro y hy
      exact (sourceStateRecurrent_iff_communicates K hK hy).mp hx
    · right
      intro y hy
      exact (sourceStateTransient_iff_communicates K hK hy).mp
        ((sourceStateTransient_iff_not_recurrent K hK x).mpr hx)
  · rintro ⟨hr,ht⟩
    exact (sourceStateTransient_iff_not_recurrent K hK x).mp
      (ht x (sourceCommunicationClass_self K x)) (hr x (sourceCommunicationClass_self K x))

/-- All three numbered source clauses, with an additional explicit all-time
AE staying assertion witnessing the probabilistic meaning of closedness. -/
theorem communicating_classes_full_source_theorem (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) :
    (Equivalence (sourceKernelCommunicates K) ∧
      (⋃ x,sourceCommunicationClass K x)=Set.univ ∧
      ∀ x y,sourceCommunicationClass K x=sourceCommunicationClass K y ∨
        Disjoint (sourceCommunicationClass K x) (sourceCommunicationClass K y)) ∧
    (∀ x,((∀ y∈sourceCommunicationClass K x,sourceStateRecurrent K hK y) ∨
      (∀ y∈sourceCommunicationClass K x,sourceStateTransient K hK y)) ∧
      ¬((∀ y∈sourceCommunicationClass K x,sourceStateRecurrent K hK y) ∧
        (∀ y∈sourceCommunicationClass K x,sourceStateTransient K hK y))) ∧
    (∀ x,(∀ y∈sourceCommunicationClass K x,sourceStateRecurrent K hK y) →
      sourceKernelClassClosed K hK (sourceCommunicationClass K x) ∧
      ∀ z∈sourceCommunicationClass K x,
        ∀ᵐ ω ∂(canonicalSourceLawFrom K hK z).measure,
          ∀ n,ω n∈sourceCommunicationClass K x) := by
  refine ⟨⟨(sourceCommunicationSetoid K).iseqv,(sourceCommunicationClass_partition K).1,
    (sourceCommunicationClass_partition K).2⟩,sourceCommunicationClass_homogeneous K hK,?_⟩
  intro x hr
  have hx := hr x (sourceCommunicationClass_self K x)
  exact ⟨sourceRecurrentClass_closed K hK x hx,
    fun z hz => sourceRecurrentClass_stays_ae K hK x hx z hz⟩

end ProSto.Markov
