import ProSto.Markov.FiniteSetObservedTrace

/-! `critrecpos`: the actual observed trace has the derived first-return
transition. Its primitive history/next-state factorization is obtained from
strong Markov at the actual successive return, with its history in F_T. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem actualFiniteSetTraceInF_next_endpoint_iff (F : Set E) (default y : F)
    (ω : ℕ → E) (k t : ℕ) (ht : actualSuccessiveSetReturn F k ω=some t)
    (hnext : ∃ s,actualSuccessiveSetReturn F (k+1) ω=some s ∧ ω s∈F) :
    actualFiniteSetTraceInF F default ω (k+1)=y ↔
      (fun i => ω (t+i))∈positiveSetHitEndpoint F y := by
  have hstep := actualSuccessiveSetReturn_step F k t ω ht
  cases hu : actualFirstPositiveSetHit F (fun i => ω (t+i)) with
  | none =>
    rw [hu] at hstep
    simp only [Option.map_none] at hstep
    obtain ⟨s,hs,_⟩ := hnext
    rw [hs] at hstep
    contradiction
  | some u =>
    rw [hu] at hstep
    have ht' : actualSuccessiveSetReturn F (k+1) ω=some (t+u) := hstep
    have hs := (actualFirstPositiveSetHit_eq_some_iff F (fun i => ω (t+i)) u).mp hu
    rw [actualFiniteSetTraceInF_of_finite F default ω (k+1) (t+u) ht' hs.2.1]
    simp only [positiveSetHitEndpoint,Set.mem_ofPred_eq,hu,Option.some.injEq]
    constructor
    · intro h
      exact ⟨u,rfl,congrArg Subtype.val h⟩
    · rintro ⟨s,hs,hsy⟩
      subst s
      exact Subtype.ext hsy

/-- The literal history/next-state factorization of the actual F-valued trace,
from the original finite excursion means and the original chain kernel. -/
theorem actualFiniteSetTraceInF_history_next_factorization
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1) (F : Set E)
    (hmean : ∀ y∈F,canonicalMeanPositiveSetHit K hK F y<⊤) (root : F)
    (k : ℕ) (a : Fin (k+1) → F) (y : F) :
    (canonicalSourceLawFrom K hK root).measure
      {ω | (∀ i : Fin (k+1),actualFiniteSetTraceInF F root ω i.val=a i) ∧
        actualFiniteSetTraceInF F root ω (k+1)=y}=
      (canonicalSourceLawFrom K hK root).measure
        {ω | ∀ i : Fin (k+1),actualFiniteSetTraceInF F root ω i.val=a i}*
          finiteSetTraceTransition K hK F (a (Fin.last k)) y := by
  let S := finiteSetCanonicalSourceProcess K hK root
  let T := actualSuccessiveSetReturnTime F k
  have hT := actualSuccessiveSetReturnTime_isStoppingTime F k
  have hTS : IsStoppingTime (sourceMarkovProcessFiltration S) T := hT
  let A : Set (ℕ → E) := {ω | ∀ i : Fin (k+1),actualFiniteSetTraceInF F root ω i.val=a i}
  have hA : MeasurableSet[hTS.measurableSpace] A :=
    actualFiniteSetTraceInF_history_stopped_measurable F root k a
  let H := generalPathStoppedAtEndpoint S.trajectory T A (a (Fin.last k))
  let C := positiveSetHitEndpoint F y
  have hC : MeasurableSet C := positiveSetHitEndpoint_measurable F y
  have hgood := canonical_successiveSetReturns_finite_ae K hK F hmean root
  have hHA : H=ᵐ[S.measure] A := by
    filter_upwards [hgood] with ω hω
    apply propext
    constructor
    · exact fun h => h.1
    · intro ha
      obtain ⟨t,ht,htF⟩ := hω k
      have hstate : (⟨ω t,htF⟩ : F)=a (Fin.last k) :=
        (actualFiniteSetTraceInF_of_finite F root ω k t ht htF).symm.trans (ha (Fin.last k))
      refine ⟨ha,Set.mem_iUnion.mpr ⟨t,?_,?_⟩⟩
      · simp only [T,actualSuccessiveSetReturnTime,ht]
      · exact congrArg Subtype.val hstate
  have hmap := sourceMarkov_unnormalized_stopped_image S T hTS (a (Fin.last k)) A hA
  have hm := measurable_generalPathRandomTimeShift S.trajectory
    (sourceMarkovProcess_coordinate_measurable S) T hTS (a (Fin.last k))
  have hmeas := congrArg (fun ρ : Measure (ℕ → E) => ρ C) hmap
  rw [Measure.map_apply hm hC,Measure.restrict_apply (hm hC),Measure.smul_apply] at hmeas
  have hJ : {ω | (∀ i : Fin (k+1),actualFiniteSetTraceInF F root ω i.val=a i) ∧
      actualFiniteSetTraceInF F root ω (k+1)=y}=ᵐ[S.measure]
      (sourceMarkovStoppedShift S T (a (Fin.last k))) ⁻¹' C ∩ H := by
    filter_upwards [hgood,hHA] with ω hω hha
    obtain ⟨t,ht,htF⟩ := hω k
    have hshift : sourceMarkovStoppedShift S T (a (Fin.last k)) ω=fun i => ω (t+i) := by
      funext i
      simp [sourceMarkovStoppedShift,generalPathRandomTimeShift,S,finiteSetCanonicalSourceProcess,
        T,actualSuccessiveSetReturnTime,ht]
    have he := actualFiniteSetTraceInF_next_endpoint_iff F root y ω k t ht (hω (k+1))
    apply propext
    change (ω∈A ∧ actualFiniteSetTraceInF F root ω (k+1)=y) ↔
      (sourceMarkovStoppedShift S T (a (Fin.last k)) ω∈C ∧ ω∈H)
    rw [hshift]
    change (ω∈A ∧ actualFiniteSetTraceInF F root ω (k+1)=y) ↔
      ((fun i => ω (t+i))∈positiveSetHitEndpoint F y ∧ ω∈H)
    rw [he,← hha]
    exact and_comm
  change S.measure _=S.measure A*finiteSetTraceTransition K hK F (a (Fin.last k)) y
  rw [measure_congr hJ]
  change S.measure ((sourceMarkovStoppedShift S T (a (Fin.last k))) ⁻¹' C ∩ H)=_
  rw [hmeas,measure_congr hHA]
  rfl

end ProSto.Markov
