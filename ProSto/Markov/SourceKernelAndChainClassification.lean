import ProSto.Markov.SourceMarkovProcessCharacterization
import ProSto.Markov.SourceIrreducibleClassPartition
import ProSto.Markov.SourceRecurrentTransientSets
import ProSto.Markov.KolmogorovSourceWeightCriterion
import ProSto.Markov.NaturalPositivePaths

/-! Kernel and chain terminology in `ch-markov.tex` lines 935–940. -/

open Set
open scoped ENNReal
namespace ProSto.Markov

variable {E : Type*} [DecidableEq E] (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)

omit [DecidableEq E] in
private theorem exists_positive_atom_of_sum_one {f : E → ℝ≥0∞} (h : ∑' y, f y = 1) :
    ∃ y, 0 < f y := by
  by_contra! hn
  have hz := ENNReal.tsum_eq_zero.mpr (fun y => le_antisymm (hn y) bot_le)
  exact zero_ne_one (hz.symm.trans h)

include hK in
/-- Even on the diagonal, universal communication supplies a strictly
positive-length path: take a positive first step, then return if needed. -/
theorem all_communicate_iff_all_positive_powers :
    (∀ x y, sourceKernelCommunicates K x y) ↔
      ∀ x y, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n x y := by
  constructor
  · intro comm x y
    rcases comm x y with rfl | ⟨hxy, _⟩
    · obtain ⟨z, hstep⟩ := exists_positive_atom_of_sum_one (hK x)
      have hxz : sourceKernelLeads K x z :=
        ⟨1, Nat.zero_lt_one, (countableKernelPower_one K x z).symm ▸ hstep⟩
      rcases comm z x with rfl | ⟨hzx, _⟩
      · exact hxz
      · exact sourceKernelLeads_trans K hxz hzx
    · exact hxy
  · exact fun h x y => Or.inr ⟨h x y, h y x⟩

include hK in
/-- Exactly one class means that the family of communication classes is
the singleton containing the whole space. Its existence witnesses
nonemptiness even if Lean permits an abstract empty state type. -/
theorem kernel_irreducible_iff_one_class_and_communication :
    (SourceCycleIrreducible K ↔ sourceIrreducibleClasses K = {univ}) ∧
    (SourceCycleIrreducible K ↔ Nonempty E ∧ ∀ x y, sourceKernelCommunicates K x y) := by
  have comm_iff := all_communicate_iff_all_positive_powers K hK
  have criterion : SourceCycleIrreducible K ↔ Nonempty E ∧ ∀ x y, sourceKernelCommunicates K x y :=
    and_congr_right fun _ => comm_iff.symm
  refine ⟨criterion.trans ⟨?_, ?_⟩, criterion⟩
  · rintro ⟨⟨x⟩, comm⟩
    have full (z : E) : sourceCommunicationClass K z = univ :=
      eq_univ_of_forall (comm z)
    ext C
    constructor
    · rintro ⟨z, rfl⟩
      exact mem_singleton_iff.mpr (full z)
    · rintro rfl
      exact ⟨x, full x⟩
  · intro h
    have hu : univ ∈ sourceIrreducibleClasses K := h ▸ mem_singleton _
    obtain ⟨z, hz⟩ := hu
    refine ⟨⟨z⟩, fun x y => ?_⟩
    have hx : sourceCommunicationClass K x ∈ sourceIrreducibleClasses K := ⟨x, rfl⟩
    rw [h, mem_singleton_iff] at hx
    show y ∈ sourceCommunicationClass K x
    simp [hx]

variable [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The kernel is recurrent when the transient set is empty, and transient
when the recurrent set is empty, without an irreducibility hypothesis. -/
theorem kernel_recurrent_transient_iff_empty_sets :
    (CanonicalKernelRecurrent K hK ↔ transientStates K hK = ∅) ∧
    (CanonicalKernelTransient K hK ↔ recurrentStates K hK = ∅) := by
  classical
  constructor
  · rw [Set.eq_empty_iff_forall_notMem]
    constructor
    · intro hr x ht
      exact (sourceStateTransient_iff_not_recurrent K hK x).mp ht
        ((sourceStateRecurrent_iff_actual_return K hK x).mpr (hr x))
    · intro hn x
      apply (sourceStateRecurrent_iff_actual_return K hK x).mp
      by_contra hr
      exact hn x ((sourceStateTransient_iff_not_recurrent K hK x).mpr hr)
  · rw [Set.eq_empty_iff_forall_notMem]
    exact ⟨fun ht x => (sourceStateTransient_iff_not_recurrent K hK x).mp (ht x),
      fun hn x => (sourceStateTransient_iff_not_recurrent K hK x).mpr (hn x)⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Source terminology for a chain on any probability space and with any initial law. -/
def SourceMarkovProcess.IsIrreducible (S : SourceMarkovProcess Ω E) : Prop :=
  SourceCycleIrreducible S.transition

def SourceMarkovProcess.IsRecurrent (S : SourceMarkovProcess Ω E) : Prop :=
  CanonicalKernelRecurrent S.transition S.transition_row_sum

def SourceMarkovProcess.IsTransient (S : SourceMarkovProcess Ω E) : Prop :=
  CanonicalKernelTransient S.transition S.transition_row_sum

/-- The three names apply to every realization of the given kernel. A
probability initial law supplies a state even when nonemptiness is not assumed. -/
theorem source_chain_kernel_terminology (S : SourceMarkovProcess Ω E) (h : S.transition = K) :
    (S.IsIrreducible ↔ sourceIrreducibleClasses K = {univ}) ∧
    (S.IsIrreducible ↔ ∀ x y, sourceKernelCommunicates K x y) ∧
    (S.IsIrreducible ↔ ∀ x y, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n x y) ∧
    (S.IsRecurrent ↔ transientStates K hK = ∅) ∧
    (S.IsTransient ↔ recurrentStates K hK = ∅) := by
  subst K
  obtain ⟨x, _⟩ := exists_positive_atom_of_sum_one S.initialLaw_sum
  obtain ⟨hclass, hcomm⟩ := kernel_irreducible_iff_one_class_and_communication S.transition hK
  have comm := hcomm.trans (and_iff_right (show Nonempty E from ⟨x⟩))
  exact ⟨hclass, comm, comm.trans (all_communicate_iff_all_positive_powers _ hK),
    kernel_recurrent_transient_iff_empty_sets _ hK⟩

end ProSto.Markov
