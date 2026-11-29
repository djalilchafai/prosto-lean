import ProSto.Markov.SourceCommunicationRecurrence
import ProSto.Markov.SourceGreenVisitMeans
import ProSto.Markov.SourceReturnProbabilityPositivePassage

/-! The recurrent/transient definition for every state of a source chain,
`ch-markov.tex` lines 806–812. The undamped Green test includes time zero. -/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {E Ω Ω' : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] [DecidableEq E]
  [MeasurableSpace Ω]

/-- Every state of every original chain has exactly one of the two source
classifications, even if the state's initial mass is zero. -/
theorem source_state_classification (S : SourceMarkovProcess Ω E) (x : E) :
    let K := S.transition
    let hK := S.transition_row_sum
    let R := sourceStateRecurrent K hK x
    let T := sourceStateTransient K hK x
    let ρ := canonicalReturnProbability K hK x x
    let G := kernelGreenPotential K x x
    (R ↔ ρ = 1) ∧ (R ↔ G = ⊤) ∧ (T ↔ ρ < 1) ∧ (T ↔ G < ⊤) ∧
      (R ∨ T) ∧ ¬ (R ∧ T) := by
  dsimp only
  have ht := sourceStateTransient_iff_not_recurrent S.transition S.transition_row_sum x
  refine ⟨Iff.rfl, sourceStateRecurrent_iff_green _ _ _, Iff.rfl, sourceStateTransient_iff_green _ _ _, ?_, ?_⟩
  · by_cases hr : sourceStateRecurrent S.transition S.transition_row_sum x
    · exact Or.inl hr
    · exact Or.inr (ht.mpr hr)
  · exact fun h => (ht.mp h.2) h.1

/-- The same kernel classifies a state identically in two realizations
with potentially different sample spaces and initial distributions. -/
theorem source_state_classification_same_transition [MeasurableSpace Ω']
    (S : SourceMarkovProcess Ω E) (S' : SourceMarkovProcess Ω' E) (h : S.transition = S'.transition) (x : E) :
    (sourceStateRecurrent S.transition S.transition_row_sum x ↔
      sourceStateRecurrent S'.transition S'.transition_row_sum x) ∧
    (sourceStateTransient S.transition S.transition_row_sum x ↔
      sourceStateTransient S'.transition S'.transition_row_sum x) := by
  rw [sourceStateRecurrent_iff_green, sourceStateRecurrent_iff_green, sourceStateTransient_iff_green,
    sourceStateTransient_iff_green, h]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- At a positive initial atom, both tests can be evaluated as conditional
quantities on the original space: return probability and total mean visits. -/
theorem source_state_classification_conditional (S : SourceMarkovProcess Ω E)
    (x : E) (hx : 0 < S.initialLaw x) :
    let K := S.transition
    let Q := sourceInitialCondition S x
    let p := Q {ω | actualPositiveHitTime x (S.trajectory ω) < ⊤}
    let g := ∫⁻ ω, (setVisitCountFrom {x} 0 (S.trajectory ω) : ℝ≥0∞) ∂Q
    (sourceStateRecurrent K S.transition_row_sum x ↔ p = 1) ∧
    (sourceStateRecurrent K S.transition_row_sum x ↔ g = ⊤) ∧
    (sourceStateTransient K S.transition_row_sum x ↔ p < 1) ∧
    (sourceStateTransient K S.transition_row_sum x ↔ g < ⊤) := by
  dsimp only
  have hp := conditional_returnProbability_finitePositivePassage S x x hx
  have hg := (source_greenVisit_conditional S x x hx).2
  change kernelGreenPotential S.transition x x =
    (∫⁻ ω, (setVisitCountFrom {x} 0 (S.trajectory ω) : ℝ≥0∞) ∂sourceInitialCondition S x) at hg
  rw [← hp, ← hg]
  exact ⟨Iff.rfl, sourceStateRecurrent_iff_green _ _ _, Iff.rfl, sourceStateTransient_iff_green _ _ _⟩

end ProSto.Markov
