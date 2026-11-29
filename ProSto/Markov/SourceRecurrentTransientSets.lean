import ProSto.Markov.SourceCommunicationRecurrence

/-! The two column headings in `ch-markov.tex` lines 836–837 and
the sets of recurrent and transient states introduced at lines 856–857. -/

open scoped ENNReal
namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- The set E_R from the chapter. -/
def recurrentStates (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) : Set E :=
  {x | sourceStateRecurrent K hK x}

/-- The set E_T defined by the positive-return probability test. -/
def transientStates (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) : Set E :=
  {x | sourceStateTransient K hK x}

/-- Membership in the two table columns, in their printed order. Every
state satisfies precisely one of the two headings. -/
theorem recurrence_table_columns (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E) :
    (x ∈ recurrentStates K hK ↔ canonicalReturnProbability K hK x x = 1) ∧
    (x ∈ transientStates K hK ↔ canonicalReturnProbability K hK x x < 1) ∧
    ((x ∈ recurrentStates K hK ∧ x ∉ transientStates K hK) ∨
     (x ∈ transientStates K hK ∧ x ∉ recurrentStates K hK)) := by
  refine ⟨Iff.rfl, Iff.rfl, ?_⟩
  have ht := sourceStateTransient_iff_not_recurrent K hK x
  by_cases hr : sourceStateRecurrent K hK x
  · exact Or.inl ⟨hr, fun h => ht.mp h hr⟩
  · exact Or.inr ⟨ht.mpr hr, hr⟩

/-- E_T is the complement of E_R in the whole state space. In particular
these sets are disjoint and exhaust E, including when E is infinite. -/
theorem recurrent_transient_set_partition (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) :
    let R := recurrentStates K hK
    let T := transientStates K hK
    T = Set.univ \ R ∧ Disjoint R T ∧ R ∪ T = Set.univ := by
  have hc : transientStates K hK = (recurrentStates K hK)ᶜ := by
    ext x
    exact sourceStateTransient_iff_not_recurrent K hK x
  dsimp only
  rw [hc]
  exact ⟨Set.compl_eq_univ_sdiff _, disjoint_compl_right, by simp⟩

end ProSto.Markov
