import ProSto.Markov.SourceClosedClassReductions
import ProSto.Markov.OneWayAccessibilityTransientSource
import ProSto.Markov.AbsorbingSingletonRecurrentClassSource
import ProSto.Markov.SourceClosedSetAbsorbingState
import ProSto.Markov.FiniteSourceClassRestriction

/-! Census exhaustiveness item `cx-markov-a:L0928-L0935`, source
`ch-markov.tex` lines 930–934 (v2):

  "Contrairement aux classes de récurrence, les classes transitoires peuvent
  ne pas être closes. Des passages à sens unique peuvent exister entre elles,
  ainsi que vers les classes de récurrence. Sur le graphe des transitions, les
  flèches qui pénètrent dans une classe close proviennent toujours d'états
  transitoires."

* General proposition (universal claim): an arrow, or more generally an
  accessibility `z → c`, entering a closed set `C` from a state `z ∉ C`
  always starts at a transient state, whose whole communication class is a
  transient class. Closedness is the source's actual-exit definition
  `sourceKernelClassClosed`; it is assumed for an arbitrary closed set (a
  closed class is a special case), with no irreducibility, finiteness or
  recurrence premise.
* Existence claims ("peuvent"): an explicit three-state kernel
  `0 → 1 → 2 ↻` in which `{0}` and `{1}` are transient classes that are not
  closed, with one-way passages `{0} → {1}` (between transient classes) and
  `{1} → {2}` (towards the closed recurrence class `{2}`).
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

section General

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
  [DecidableEq E]

/-- Nothing inside a closed set leads to a state outside it. -/
theorem census_closedSet_no_lead_out (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w = 1)
    (C : Set E) (hC : sourceKernelClassClosed K hK C) {c z : E} (hc : c ∈ C) (hz : z ∉ C) :
    ¬ sourceKernelLeads K c z := by
  rintro ⟨n, _, hp⟩
  exact hp.ne' (sourceKernel_power_zero_outside K C
    ((closedSet_iff_no_exit_edge K hK C).mp hC) c hc n z hz)

/-- Lines 933–934, accessibility form: if a state `z` outside a closed set `C`
leads to some state of `C`, then `z` is transient, its communication class is a
transient class, and the passage is one-way. -/
theorem census_lead_into_closedSet_transient (K : E → E → ℝ≥0∞)
    (hK : ∀ z, ∑' w, K z w = 1) (C : Set E) (hC : sourceKernelClassClosed K hK C)
    {z c : E} (hz : z ∉ C) (hc : c ∈ C) (hzc : sourceKernelLeads K z c) :
    sourceStateTransient K hK z ∧
      sourceIsTransientClass K hK (sourceCommunicationClass K z) ∧
      ¬ sourceKernelLeads K c z := by
  have hno := census_closedSet_no_lead_out K hK C hC hc hz
  have ht : sourceStateTransient K hK z :=
    canonical_oneWayAccessibility_transient_source K hK z c hzc hno
  refine ⟨ht, ?_, hno⟩
  have hmem : sourceCommunicationClass K z ∈ sourceIrreducibleClasses K := ⟨z, rfl⟩
  rcases (source_irreducibleClass_homogeneous K hK hmem).1 with hr | htc
  · exact absurd (hr.2 z (sourceCommunicationClass_self K z))
      (fun h => (ne_of_lt ht) h)
  · exact htc

/-- Lines 933–934, arrow form: an arrow `z → c` of the transition graph
(`P(z,c) > 0`) entering a closed set from outside starts at a transient state. -/
theorem census_arrow_into_closedSet_transient (K : E → E → ℝ≥0∞)
    (hK : ∀ z, ∑' w, K z w = 1) (C : Set E) (hC : sourceKernelClassClosed K hK C)
    {z c : E} (hz : z ∉ C) (hc : c ∈ C) (hzc : 0 < K z c) :
    sourceStateTransient K hK z ∧
      sourceIsTransientClass K hK (sourceCommunicationClass K z) ∧
      ¬ sourceKernelLeads K c z :=
  census_lead_into_closedSet_transient K hK C hC hz hc
    ⟨1, Nat.one_pos, (countableKernelPower_one K z c).symm ▸ hzc⟩

/-- Equivalent contrapositive: a recurrent state outside a closed set has no
arrow into it and does not even lead into it. -/
theorem census_recurrent_outside_closedSet_no_entry (K : E → E → ℝ≥0∞)
    (hK : ∀ z, ∑' w, K z w = 1) (C : Set E) (hC : sourceKernelClassClosed K hK C)
    {z : E} (hz : z ∉ C) (hr : sourceStateRecurrent K hK z) :
    ∀ c ∈ C, K z c = 0 ∧ ¬ sourceKernelLeads K z c := by
  intro c hc
  have hnl : ¬ sourceKernelLeads K z c := fun h =>
    (ne_of_lt (census_lead_into_closedSet_transient K hK C hC hz hc h).1) hr
  refine ⟨?_, hnl⟩
  by_contra hne
  exact hnl ⟨1, Nat.one_pos, (countableKernelPower_one K z c).symm ▸ pos_iff_ne_zero.mpr hne⟩

end General

section Example

/-- Successor map of the example `0 → 1 → 2 ↻`. -/
def censusChainNext : Fin 3 → Fin 3 := ![1, 2, 2]

/-- Deterministic kernel of the example: `P(x, y) = 1` iff `y = next x`. -/
def censusChainKernel (x y : Fin 3) : ℝ≥0∞ := if y = censusChainNext x then 1 else 0

theorem censusChainKernel_row_sum (x : Fin 3) : ∑' y, censusChainKernel x y = 1 := by
  rw [tsum_fintype]
  simp [censusChainKernel]

private theorem chain_leads_of_edge {x y : Fin 3} (h : y = censusChainNext x) :
    sourceKernelLeads censusChainKernel x y :=
  ⟨1, Nat.one_pos, by rw [countableKernelPower_one]; simp [censusChainKernel, h]⟩

private theorem chain_closed_12 :
    sourceKernelClassClosed censusChainKernel censusChainKernel_row_sum {1, 2} := by
  apply (closedSet_iff_no_exit_edge _ _ _).mpr
  intro u hu v hv
  simp only [mem_insert_iff, mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> fin_cases v <;> simp_all [censusChainKernel, censusChainNext]

private theorem chain_closed_2 :
    sourceKernelClassClosed censusChainKernel censusChainKernel_row_sum {2} :=
  (absorbingState_iff_diagonal_one _ _ 2).mpr (by simp [censusChainKernel, censusChainNext])

private theorem chain_not_lead_0 (y : Fin 3) : ¬ sourceKernelLeads censusChainKernel y 0 := by
  rintro ⟨n, hn, hp⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 (w : Fin 3) : censusChainKernel w 0 = 0 := by
    fin_cases w <;> simp [censusChainKernel, censusChainNext]
  have : countableKernelPower censusChainKernel (m + 1) y 0 = 0 := by
    change ∑' w, countableKernelPower censusChainKernel m y w * censusChainKernel w 0 = 0
    simp [h0]
  exact hp.ne' this

private theorem chain_not_lead_2_1 : ¬ sourceKernelLeads censusChainKernel 2 1 :=
  census_closedSet_no_lead_out _ _ _ chain_closed_2 (by simp) (by simp)

private theorem chain_class_0 : sourceCommunicationClass censusChainKernel 0 = {0} := by
  ext y
  constructor
  · rintro (rfl | ⟨_, hy0⟩)
    · rfl
    · exact (chain_not_lead_0 y hy0).elim
  · rintro rfl
    exact sourceKernelCommunicates_refl _ _

private theorem chain_class_1 : sourceCommunicationClass censusChainKernel 1 = {1} := by
  ext y
  constructor
  · rintro (rfl | ⟨h1y, hy1⟩)
    · rfl
    · by_contra hne
      have hy : y ∈ ({1, 2} : Set (Fin 3)) := by
        by_contra hout
        exact census_closedSet_no_lead_out _ _ _ chain_closed_12 (by simp) hout h1y
      have hy2 : y = 2 := by
        simp only [mem_insert_iff, mem_singleton_iff] at hy
        exact hy.resolve_left hne
      exact chain_not_lead_2_1 (hy2 ▸ hy1)
  · rintro rfl
    exact sourceKernelCommunicates_refl _ _

/-- Lines 930–932, existence: the kernel `0 → 1 → 2 ↻` on three states has
exactly the classes `{0}`, `{1}`, `{2}`; `{0}` and `{1}` are transient classes
that are not closed; `{2}` is a closed recurrence class; the passages
`{0} → {1}` (between two transient classes) and `{1} → {2}` (from a transient
class to a recurrence class) are one-way. -/
theorem census_transient_classes_not_closed_oneWay_example :
    (∀ x, ∑' y, censusChainKernel x y = 1) ∧
    sourceIrreducibleClasses censusChainKernel = {{0}, {1}, {2}} ∧
    sourceIsTransientClass censusChainKernel censusChainKernel_row_sum {0} ∧
    ¬ sourceKernelClassClosed censusChainKernel censusChainKernel_row_sum {0} ∧
    sourceIsTransientClass censusChainKernel censusChainKernel_row_sum {1} ∧
    ¬ sourceKernelClassClosed censusChainKernel censusChainKernel_row_sum {1} ∧
    sourceIsRecurrenceClass censusChainKernel censusChainKernel_row_sum {2} ∧
    sourceKernelClassClosed censusChainKernel censusChainKernel_row_sum {2} ∧
    (sourceKernelLeads censusChainKernel 0 1 ∧ ¬ sourceKernelLeads censusChainKernel 1 0) ∧
    (sourceKernelLeads censusChainKernel 1 2 ∧ ¬ sourceKernelLeads censusChainKernel 2 1) := by
  have l01 : sourceKernelLeads censusChainKernel 0 1 := chain_leads_of_edge rfl
  have l12 : sourceKernelLeads censusChainKernel 1 2 := chain_leads_of_edge rfl
  have t0 := canonical_oneWayAccessibility_transient_source _ censusChainKernel_row_sum 0 1
    l01 (chain_not_lead_0 1)
  have t1 := canonical_oneWayAccessibility_transient_source _ censusChainKernel_row_sum 1 2
    l12 chain_not_lead_2_1
  have a2 := canonical_absorbing_singleton_recurrentClass_source _ censusChainKernel_row_sum 2
    chain_closed_2
  have notClosed (x : Fin 3) (hx : censusChainNext x ≠ x) :
      ¬ sourceKernelClassClosed censusChainKernel censusChainKernel_row_sum {x} := by
    intro hc
    have := (closedSet_iff_no_exit_edge _ _ _).mp hc x rfl (censusChainNext x) (by simpa using hx)
    simp [censusChainKernel] at this
  refine ⟨censusChainKernel_row_sum, ?_, ⟨⟨0, chain_class_0⟩, ?_⟩, notClosed 0 (by decide),
    ⟨⟨1, chain_class_1⟩, ?_⟩, notClosed 1 (by decide),
    (source_recurrenceClass_criterion_and_closed _ _ _).1.mpr ⟨2, a2.1, a2.2⟩, chain_closed_2,
    ⟨l01, chain_not_lead_0 1⟩, ⟨l12, chain_not_lead_2_1⟩⟩
  · ext C
    constructor
    · rintro ⟨x, rfl⟩
      fin_cases x
      · simp [chain_class_0]
      · simp [chain_class_1]
      · simp [a2.2]
    · rintro (rfl | rfl | h)
      · exact ⟨0, chain_class_0⟩
      · exact ⟨1, chain_class_1⟩
      · have : C = {2} := h
        exact ⟨2, a2.2.trans this.symm⟩
  · intro x hx
    rw [mem_singleton_iff] at hx
    exact hx ▸ t0
  · intro x hx
    rw [mem_singleton_iff] at hx
    exact hx ▸ t1

end Example

end ProSto.Markov
