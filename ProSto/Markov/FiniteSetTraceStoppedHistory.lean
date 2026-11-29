import ProSto.Markov.FiniteSetSuccessiveReturnShift
import ProSto.Markov.SourceStrongMarkovComplete

/-! `critrecpos`: the observed trace and its actual history are measurable
in the original natural stopping fields. No adaptedness or stopped-past
condition of the embedded process is supplied as a premise. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Primitive source process on its canonical trajectory space, with no
strong-Markov or shifted-law field. -/
def finiteSetCanonicalSourceProcess (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) : SourceMarkovProcess (ℕ → E) E :=
  let L := canonicalSourceLawFrom K hK x
  { measure := L.measure
    probability := L.probability
    trajectory := id
    measurable_trajectory := measurable_id
    initialLaw := L.initialLaw
    initialLaw_sum := L.initialLaw_sum
    transition := L.transition
    transition_row_sum := L.transition_row_sum
    initial_atom := L.initial_atom
    markov_conditional := L.markov_conditional }

/-- The process wrapper has exactly the existing observed-prefix filtration. -/
theorem finiteSetCanonicalSourceProcess_filtration (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) :
    sourceMarkovProcessFiltration (finiteSetCanonicalSourceProcess K hK x)=
      constructCmNaturalPathFiltration (E := E) := rfl

/-- The stopped state with the explicit fallback only at infinite time. -/
def finiteSetStoppedState (T : (ℕ → E) → WithTop ℕ) (default : E) (ω : ℕ → E) : E :=
  constructCmRandomTimeShift T default ω 0

/-- A stopped state is measurable in the exact stopped sigma-algebra,
including the chosen value on the infinite stopping-time fiber. -/
theorem finiteSetStoppedState_measurable (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T) (default : E) :
    Measurable[hT.measurableSpace] (finiteSetStoppedState T default) := by
  letI : MeasurableSpace (ℕ → E) := hT.measurableSpace
  have hfiber (y : E) : MeasurableSet[hT.measurableSpace]
      {ω | finiteSetStoppedState T default ω=y} := by
    have he : {ω | finiteSetStoppedState T default ω=y}=
        constructCmFiniteStoppedEndpoint T y ∪
          (if default=y then {ω | T ω=⊤} else ∅) := by
      ext ω
      cases ht : T ω with
      | top => simp [finiteSetStoppedState,constructCmFiniteStoppedEndpoint,
          constructCmRandomTimeShift,ht]
      | coe t => simp [finiteSetStoppedState,constructCmFiniteStoppedEndpoint,
          constructCmRandomTimeShift,ht]
    rw [he]
    apply (measurableSet_constructCmFiniteStoppedEndpoint T hT y).union
    split_ifs
    · exact (measurableSet_singleton (⊤ : WithTop ℕ)).preimage hT.measurable
    · exact MeasurableSet.empty
  intro A _
  have he : (finiteSetStoppedState T default) ⁻¹' A=
      ⋃ y : A,{ω | finiteSetStoppedState T default ω=y.val} := by
    ext ω
    simp
  rw [he]
  exact MeasurableSet.iUnion (fun y => hfiber y)

/-- The actual observed sequence of successive F-return states. -/
def actualFiniteSetTrace (F : Set E) (default : E) (ω : ℕ → E) (k : ℕ) : E :=
  finiteSetStoppedState (actualSuccessiveSetReturnTime F k) default ω

/-- Every complete trace prefix is known in the original stopped past at its
last return. This is the stopping-field condition needed by strong Markov. -/
theorem actualFiniteSetTrace_prefix_stopped_measurable (F : Set E) (default : E) (k : ℕ) :
    Measurable[(actualSuccessiveSetReturnTime_isStoppingTime F k).measurableSpace]
      (fun ω : ℕ → E => fun i : Fin (k+1) => actualFiniteSetTrace F default ω i.val) := by
  letI : MeasurableSpace (ℕ → E) := (actualSuccessiveSetReturnTime_isStoppingTime F k).measurableSpace
  apply measurable_pi_iff.mpr
  intro i
  have hi := actualSuccessiveSetReturnTime_isStoppingTime F i.val
  have hk := actualSuccessiveSetReturnTime_isStoppingTime F k
  have hle : (actualSuccessiveSetReturnTime F i.val)≤actualSuccessiveSetReturnTime F k :=
    fun ω => actualSuccessiveSetReturnTime_monotone F ω (by omega)
  exact (finiteSetStoppedState_measurable _ hi default).mono
    (hi.measurableSpace_mono hk hle) le_rfl

end ProSto.Markov
