import ProSto.Markov.FiniteSetTraceAEFiniteness

/-! `critrecpos`: the actual observed return trace as an F-valued process,
with its history derived to be measurable in the original stopping field. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Totalization into F only affects invalid starting paths or infinite
returns; those events will be proved null under the original hypotheses. -/
def finiteSetTraceProject (F : Set E) (default : F) (x : E) : F :=
  if h : x∈F then ⟨x,h⟩ else default

/-- The literal F-valued sequence X_(T^k), with explicit fallback. -/
def actualFiniteSetTraceInF (F : Set E) (default : F) (ω : ℕ → E) (k : ℕ) : F :=
  finiteSetTraceProject F default (actualFiniteSetTrace F default.val ω k)

/-- On a finite return ending in F, the trace is exactly the actual endpoint. -/
theorem actualFiniteSetTraceInF_of_finite (F : Set E) (default : F)
    (ω : ℕ → E) (k t : ℕ) (ht : actualSuccessiveSetReturn F k ω=some t) (hF : ω t∈F) :
    actualFiniteSetTraceInF F default ω k=⟨ω t,hF⟩ := by
  simp [actualFiniteSetTraceInF,finiteSetTraceProject,actualFiniteSetTrace,finiteSetStoppedState,
    constructCmRandomTimeShift,actualSuccessiveSetReturnTime,ht,hF]

/-- The actual trace prefix is measurable in the original stopped sigma-algebra. -/
theorem actualFiniteSetTraceInF_prefix_stopped_measurable (F : Set E) (default : F) (k : ℕ) :
    Measurable[(actualSuccessiveSetReturnTime_isStoppingTime F k).measurableSpace]
      (fun ω : ℕ → E => fun i : Fin (k+1) => actualFiniteSetTraceInF F default ω i.val) := by
  have hm : Measurable (fun z : Fin (k+1) → E => fun i => finiteSetTraceProject F default (z i)) :=
    measurable_pi_iff.mpr fun i => (measurable_of_countable (finiteSetTraceProject F default)).comp (measurable_pi_apply i)
  exact hm.comp (actualFiniteSetTrace_prefix_stopped_measurable F default.val k)

/-- The full original-time history cylinder has the precise stopped
measurability required for the strong-Markov transition calculation. -/
theorem actualFiniteSetTraceInF_history_stopped_measurable (F : Set E) (default : F)
    (k : ℕ) (a : Fin (k+1) → F) :
    MeasurableSet[(actualSuccessiveSetReturnTime_isStoppingTime F k).measurableSpace]
      {ω : ℕ → E | ∀ i : Fin (k+1),actualFiniteSetTraceInF F default ω i.val=a i} := by
  have h := (measurableSet_singleton a).preimage
    (actualFiniteSetTraceInF_prefix_stopped_measurable F default k)
  simpa only [Set.preimage,Set.mem_singleton_iff,funext_iff] using h

/-- The actual full trace is an ambient measurable random trajectory. -/
theorem actualFiniteSetTraceInF_measurable (F : Set E) (default : F) :
    Measurable (actualFiniteSetTraceInF F default) := by
  apply measurable_pi_iff.mpr
  intro k
  have hs := actualFiniteSetTraceInF_prefix_stopped_measurable F default k
  have hk := actualSuccessiveSetReturnTime_isStoppingTime F k
  have hc := (measurable_pi_apply (Fin.last k)).comp hs
  exact hc.mono hk.measurableSpace_le le_rfl

end ProSto.Markov
