import ProSto.Markov.RecurrentClassCaptureAlternativeSource

/-! The existential "may" in ch-markov.tex:923–924, first sentence only.
The deterministic successor chain on ℕ has infinitely many transient states
and escapes forever without entering a recurrent class. This is a concrete
source Markov process on Unit, verified from the primitive history rule;
it is not a formalization of the neighboring Bernoulli(p) example. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

def sourceSuccessorKernel (x y : ℕ) : ℝ≥0∞ := if y=x+1 then 1 else 0

theorem sourceSuccessorKernel_rows (x : ℕ) : ∑' y,sourceSuccessorKernel x y=1 := by
  simp [sourceSuccessorKernel]

theorem sourceSuccessorKernel_power (n x y : ℕ) :
    countableKernelPower sourceSuccessorKernel n x y=if y=x+n then 1 else 0 := by
  induction n generalizing y with
  | zero => simp [countableKernelPower,eq_comm]
  | succ n ih =>
    rw [countableKernelPower,countableKernelComp]
    simp_rw [ih,ite_mul,one_mul,zero_mul]
    simp [sourceSuccessorKernel,Nat.add_assoc]

theorem sourceSuccessorKernel_returnProbability (x : ℕ) :
    canonicalReturnProbability sourceSuccessorKernel sourceSuccessorKernel_rows x x=0 := by
  have ht (n : ℕ) : countableKernelPower sourceSuccessorKernel (n+1) x x=0 := by
    rw [sourceSuccessorKernel_power]
    simp
  have hg : kernelGreenPotentialStar sourceSuccessorKernel x x=0 := by
    simp [kernelGreenPotentialStar,ht]
  have h := ((canonical_markovGH_source_theorem sourceSuccessorKernel sourceSuccessorKernel_rows).2.2.1
    x (by rw [hg]; norm_num) x).2
  simpa [hg] using h

theorem sourceSuccessorKernel_all_transient :
    ∀ x,sourceStateTransient sourceSuccessorKernel sourceSuccessorKernel_rows x := by
  intro x
  change canonicalReturnProbability _ _ x x<1
  rw [sourceSuccessorKernel_returnProbability]
  norm_num

theorem sourceSuccessorKernel_no_recurrent :
    ∀ x,¬sourceStateRecurrent sourceSuccessorKernel sourceSuccessorKernel_rows x := by
  intro x h
  change canonicalReturnProbability _ _ x x=1 at h
  rw [sourceSuccessorKernel_returnProbability] at h
  exact zero_ne_one h

/-- Primitive actual chain X_n=n on a singleton probability space. -/
def sourceSuccessorProcess : SourceMarkovProcess Unit ℕ where
  measure := Measure.dirac ()
  probability := inferInstance
  trajectory := fun _ n => n
  measurable_trajectory := measurable_const
  initialLaw := fun z => if z=0 then 1 else 0
  initialLaw_sum := by simp
  transition := sourceSuccessorKernel
  transition_row_sum := sourceSuccessorKernel_rows
  initial_atom := by
    intro z
    by_cases hz : z=0 <;> simp [hz,eq_comm]
  markov_conditional := by
    intro n a y hpos
    have ha : ∀ i : Fin (n+1), i.val=a i := by
      by_contra h
      have he : {ω : Unit | ∀ i : Fin (n+1), i.val=a i}=∅ := by
        ext ω
        simp [h]
      rw [he,measure_empty] at hpos
      exact hpos rfl
    have hl : a (Fin.last n)=n := (ha (Fin.last n)).symm
    by_cases hy : y=n+1 <;> simp [ha,hl,sourceSuccessorKernel,hy,eq_comm]

/-- A whole infinite transient set, with no recurrent states. -/
theorem sourceSuccessorProcess_infinite_transientSet_source :
    {x : ℕ | sourceStateTransient sourceSuccessorProcess.transition
      sourceSuccessorProcess.transition_row_sum x}=Set.univ ∧
    {x : ℕ | sourceStateTransient sourceSuccessorProcess.transition
      sourceSuccessorProcess.transition_row_sum x}.Infinite ∧
    ¬∃ x,sourceStateRecurrent sourceSuccessorProcess.transition
      sourceSuccessorProcess.transition_row_sum x := by
  have ht : {x : ℕ | sourceStateTransient sourceSuccessorProcess.transition
      sourceSuccessorProcess.transition_row_sum x}=Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]
    exact sourceSuccessorKernel_all_transient x
  refine ⟨ht,?_,?_⟩
  · rw [ht]
    exact Set.infinite_univ
  · rintro ⟨x,hx⟩
    exact sourceSuccessorKernel_no_recurrent x hx

/-- Every actual path escapes each bounded region and never enters any
recurrent state or recurrent class. These events hold everywhere, hence AE. -/
theorem sourceSuccessorProcess_neverCaptured_escape_source :
    ∀ ω : Unit,
      (∀ n,sourceSuccessorProcess.trajectory ω n=n) ∧
      (∀ n,sourceStateTransient sourceSuccessorProcess.transition
        sourceSuccessorProcess.transition_row_sum (sourceSuccessorProcess.trajectory ω n)) ∧
      (¬∃ n,sourceStateRecurrent sourceSuccessorProcess.transition
        sourceSuccessorProcess.transition_row_sum (sourceSuccessorProcess.trajectory ω n)) ∧
      (¬sourcePathCapturedByRecurrentClass sourceSuccessorProcess.transition
        sourceSuccessorProcess.transition_row_sum (sourceSuccessorProcess.trajectory ω)) ∧
      (∀ b : ℕ,∃ N : ℕ,∀ n≥N,b<sourceSuccessorProcess.trajectory ω n) := by
  intro ω
  refine ⟨fun _ => rfl,fun n => sourceSuccessorKernel_all_transient n,?_,?_,?_⟩
  · rintro ⟨n,hn⟩
    exact sourceSuccessorKernel_no_recurrent n hn
  · rintro ⟨n,hn,_⟩
    exact sourceSuccessorKernel_no_recurrent n hn
  · intro b
    exact ⟨b+1,fun n hn => Nat.lt_of_lt_of_le (Nat.lt_succ_self b) hn⟩

/-- Literal probability-one never-capture and escape event of the model. -/
theorem sourceSuccessorProcess_neverCaptured_probability_one_source :
    sourceSuccessorProcess.measure {ω |
      ¬sourcePathCapturedByRecurrentClass sourceSuccessorProcess.transition
        sourceSuccessorProcess.transition_row_sum (sourceSuccessorProcess.trajectory ω) ∧
      ∀ b : ℕ,∃ N : ℕ,∀ n≥N,b<sourceSuccessorProcess.trajectory ω n}=1 := by
  have hs : {ω : Unit |
      ¬sourcePathCapturedByRecurrentClass sourceSuccessorProcess.transition
        sourceSuccessorProcess.transition_row_sum (sourceSuccessorProcess.trajectory ω) ∧
      ∀ b : ℕ,∃ N : ℕ,∀ n≥N,b<sourceSuccessorProcess.trajectory ω n}=Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]
    have h := sourceSuccessorProcess_neverCaptured_escape_source ω
    exact ⟨h.2.2.2.1,h.2.2.2.2⟩
  rw [hs]
  exact sourceSuccessorProcess.probability.measure_univ

/-- Literal existential reading of both occurrences of "may": a genuine
countably infinite source model has an infinite transient set, no recurrent
states, and probability-one actual escape without recurrent-class capture. -/
theorem source_infiniteTransient_neverCaptured_model_exists_source :
    ∃ S : SourceMarkovProcess Unit ℕ,
      {x : ℕ | sourceStateTransient S.transition S.transition_row_sum x}.Infinite ∧
      (∀ x,¬sourceStateRecurrent S.transition S.transition_row_sum x) ∧
      (∀ ω : Unit,∀ n,S.trajectory ω n=n) ∧
      S.measure {ω |
        ¬sourcePathCapturedByRecurrentClass S.transition S.transition_row_sum (S.trajectory ω) ∧
        ∀ b : ℕ,∃ N : ℕ,∀ n≥N,b<S.trajectory ω n}=1 := by
  exact ⟨sourceSuccessorProcess,
    sourceSuccessorProcess_infinite_transientSet_source.2.1,
    sourceSuccessorKernel_no_recurrent,
    fun ω => (sourceSuccessorProcess_neverCaptured_escape_source ω).1,
    sourceSuccessorProcess_neverCaptured_probability_one_source⟩

end ProSto.Markov
