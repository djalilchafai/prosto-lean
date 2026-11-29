import ProSto.Poisson.CtmcActualDiscreteExit
import ProSto.Markov.SourceStrongMarkovComplete

/-! The actual discrete embedded indices are stopping times for the
original observed natural filtration. This supplies the source strong-Markov
step without a stopping-time/trace-process contract as an endpoint premise. -/
open MeasureTheory ProbabilityTheory Set Classical
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [Countable E]
    [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sourceCtmcEmbeddedIndex_isStoppingTime (S : SourceMarkovProcess Ω E) (k : ℕ) :
    IsStoppingTime (sourceMarkovProcessFiltration S)
      (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) k) := by
  classical
  intro m
  change MeasurableSet[MeasurableSpace.comap (generalPathPrefix S.trajectory m) MeasurableSpace.pi]
    {ω | sourceCtmcEmbeddedIndex (S.trajectory ω) k  ≤  (m : WithTop ℕ)}
  rw [MeasurableSpace.measurableSet_comap]
  let B : Set (Fin (m+1)  →  E) := {a | k  ≤  ((Finset.range m).filter
    (fun j => if h : j < m then a ⟨j+1,by omega⟩  ≠  a ⟨j,by omega⟩ else False)).card}
  refine ⟨B,(Set.to_countable B).measurableSet,?_⟩
  ext ω
  change (generalPathPrefix S.trajectory m ω ∈ B) ↔
    sourceCtmcEmbeddedIndex (S.trajectory ω) k ≤ (m : WithTop ℕ)
  rw [sourceCtmcEmbeddedIndex_le_iff]
  change (k  ≤  ((Finset.range m).filter (fun j => if h : j < m then
    generalPathPrefix S.trajectory m ω ⟨j+1,by omega⟩  ≠ 
      generalPathPrefix S.trajectory m ω ⟨j,by omega⟩ else False)).card)  ↔  _
  have he : ((Finset.range m).filter (fun j => if h : j < m then
      generalPathPrefix S.trajectory m ω ⟨j+1,by omega⟩  ≠ 
        generalPathPrefix S.trajectory m ω ⟨j,by omega⟩ else False)) =
      (Finset.range m).filter (fun j => S.trajectory ω (j+1)  ≠  S.trajectory ω j) := by
    apply Finset.filter_congr
    intro j hj
    simp only [Finset.mem_range.mp hj,dite_true]
    rfl
  rw [he]
  rfl

theorem sourceCtmcEmbeddedIndex_measurable (S : SourceMarkovProcess Ω E) (k : ℕ) :
    Measurable (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) k) :=
  (sourceCtmcEmbeddedIndex_isStoppingTime S k).measurable.mono
    (sourceCtmcEmbeddedIndex_isStoppingTime S k).measurableSpace_le le_rfl

theorem sourceCtmcEmbeddedEndpointEvent_measurable (S : SourceMarkovProcess Ω E) (k : ℕ) (x : E) :
    MeasurableSet (sourceMarkovEndpointEvent S
      (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) k) x) :=
  sourceMarkovEndpointEvent_measurable S _ (sourceCtmcEmbeddedIndex_isStoppingTime S k) x

end ProSto.Poisson
