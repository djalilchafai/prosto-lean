import ProSto.Martingales.BoundedStoppingCharacterization
import ProSto.Martingales.RandomStoppingSourceUniformIntegrability

/-! The bounded-stopping converse with the chapter's possibly infinite-valued
stopping times, and both printed event decompositions. -/
open MeasureTheory Set
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [m : MeasurableSpace Ω]

theorem source_martingale_iff_all_bounded_stops (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m) (X : ℕ → Ω → ℝ) :
    Martingale X F P ↔ Adapted F X ∧ (∀ n, Integrable (X n) P) ∧
      ∀ (T : Ω → WithTop ℕ), IsStoppingTime F T → (∃ N : ℕ, ∀ᵐ ω ∂P, T ω ≤ N) →
        (∫ ω, stoppedValue X T ω ∂P)=∫ ω, X 0 ω ∂P := by
  constructor
  · intro h
    refine ⟨h.stronglyAdapted.adapted,h.integrable,fun T hT ⟨N,hb⟩ => ?_⟩
    exact (((doobStopping_full_source_theorem P F X T hT).1 h).2.2 (Or.inl ⟨N,hb⟩)).2
  · rintro ⟨ha,hi,he⟩
    apply (martingale_iff_boundedStoppingExpectation P F X).mpr
    refine ⟨fun n => (ha n).stronglyMeasurable,hi,?_⟩
    intro T hT ⟨N,hN⟩
    have hs : IsStoppingTime F (fun ω => (T ω:WithTop ℕ)) := by
      intro n; simpa only [Nat.cast_withTop,WithTop.coe_le_coe] using hT n
    have hh := he _ hs ⟨N,hN.mono (fun ω hw => by exact_mod_cast hw)⟩
    exact hh

theorem source_two_step_integral_equivalence (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (hi : ∀ n, Integrable (X n) P) (n : ℕ) (A : Set Ω) (ha : MeasurableSet A) :
    (∫ ω in A, X (n+1) ω ∂P)=(∫ ω in A, X n ω ∂P) ↔
      (∫ ω, X (n+1) ω ∂P)=(∫ ω, twoStepIndicatorSplit X A n ω ∂P) := by
  classical
  have eqf : twoStepIndicatorSplit X A n = A.indicator (X n) + Aᶜ.indicator (X (n+1)) := by
    funext ω; by_cases h : ω∈A <;> simp [twoStepIndicatorSplit,h]
  have hsum := integral_add_compl ha (hi (n+1))
  rw [eqf,integral_add' ((hi n).indicator ha) ((hi (n+1)).indicator ha.compl),
    integral_indicator ha,integral_indicator ha.compl]
  constructor <;> intro h <;> linarith

theorem source_bounded_stop_converse_test (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m) (X : ℕ → Ω → ℝ) (ha : Adapted F X) (hi : ∀ n, Integrable (X n) P)
    (he : ∀ (T : Ω → WithTop ℕ), IsStoppingTime F T → (∃ N : ℕ, ∀ᵐ ω ∂P, T ω ≤ N) →
      (∫ ω, stoppedValue X T ω ∂P)=∫ ω, X 0 ω ∂P)
    (n : ℕ) (A : Set Ω) (hA : MeasurableSet[F n] A) :
    let T := fun ω => (twoStepStoppingTime A n ω : WithTop ℕ)
    let U := fun _ : Ω => ((n+1:ℕ):WithTop ℕ)
    IsStoppingTime F T ∧ IsStoppingTime F U ∧ (∀ ω, T ω ≤ n+1 ∧ U ω ≤ n+1) ∧
      (∀ ω, (ω∈A → T ω=n) ∧ (ω∉A → T ω=n+1)) ∧
      (∫ ω, X (n+1) ω ∂P)=(∫ ω, stoppedValue X U ω ∂P) ∧
      (∫ ω, X 0 ω ∂P)=(∫ ω, twoStepIndicatorSplit X A n ω ∂P) ∧
      (∫ ω, twoStepIndicatorSplit X A n ω ∂P)=(∫ ω, stoppedValue X T ω ∂P) ∧
      (∫ ω, twoStepIndicatorSplit X A n ω ∂P)=(∫ ω, X (n+1) ω ∂P) ∧
      ((∫ ω in A, X (n+1) ω ∂P)=(∫ ω in A, X n ω ∂P) ↔
        (∫ ω, X (n+1) ω ∂P)=(∫ ω, twoStepIndicatorSplit X A n ω ∂P)) ∧
      (∫ ω in A, X (n+1) ω ∂P)=(∫ ω in A, X n ω ∂P) ∧
      P[X (n+1)|F n] =ᵐ[P] X n := by
  classical
  intro T U
  have hM := (source_martingale_iff_all_bounded_stops P F X).mpr ⟨ha,hi,he⟩
  have hT : IsStoppingTime F T := by
    intro j; simpa only [T,Nat.cast_withTop,WithTop.coe_le_coe] using twoStepStoppingTime_isStoppingTime F A n hA j
  have hU : IsStoppingTime F U := isStoppingTime_const F (n+1)
  have bT (ω) : T ω ≤ ((n+1:ℕ):WithTop ℕ) := WithTop.coe_le_coe.mpr (twoStepStoppingTime_bounded A n ω)
  have exT := he T hT ⟨n+1,ae_of_all _ bT⟩
  have exU := he U hU ⟨n+1,ae_of_all _ (fun _ => le_rfl)⟩
  have es : (∫ ω, stoppedValue X T ω ∂P)=(∫ ω, twoStepIndicatorSplit X A n ω ∂P) :=
    integral_process_at_twoStepStoppingTime P X A n
  have en : (∫ ω, X (n+1) ω ∂P)=(∫ ω, stoppedValue X U ω ∂P) := rfl
  have eqstep := (martingale_iff_boundedStoppingExpectation P F X).mp hM
  have ev := (setIntegral_succ_eq_of_boundedStoppingExpectation P F X hi eqstep.2.2 n A hA).symm
  have etot := es.symm.trans (exT.trans (exU.symm.trans en.symm))
  refine ⟨hT,hU,fun ω => ?_,fun ω => ?_,en,exT.symm.trans es,es.symm,etot,
    source_two_step_integral_equivalence P X hi n A ((F.le n) A hA),ev,hM.condExp_ae_eq n.le_succ⟩
  · simpa only [←Nat.cast_withTop,Nat.cast_add,Nat.cast_one,U] using (show T ω ≤ ((n+1:ℕ):WithTop ℕ) ∧ U ω ≤ ((n+1:ℕ):WithTop ℕ) from ⟨bT ω,le_rfl⟩)
  · constructor <;> intro hw <;> simp [T,twoStepStoppingTime,hw]

end ProSto.Martingales
