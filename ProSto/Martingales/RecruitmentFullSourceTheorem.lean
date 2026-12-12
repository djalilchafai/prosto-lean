import ProSto.Martingales.RecruitmentThresholdInfimum
import ProSto.Martingales.RecruitmentSuccessFormula
import ProSto.Martingales.RecruitmentStoppedSuccess

/-! Full active recruitment theorem, ch-martingales.tex1110–1180, from the
original iid atomless real scores. Arrival i+1 is represented by i : Fin N;
Snell coordinate n represents source time n+1. No rank-law, continuation or
optimality contract is an input. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

theorem recruitment_conditional_gain_pointwise
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (i : Fin N) :
    P[{ω | recruitmentAbsoluteRankZero Z i ω=0}.indicator (fun _ => (1 : ℝ)) |
      recruitmentRankFiltration Z hZ i.val] = recruitmentGain Z i.val := by
  apply recruitment_observable_ae_eq_pointwise P μ Z hZ hl hi
    (recruitmentRankFiltration Z hZ i.val) (recruitmentRankFiltration_le_full_observation Z hZ i.val)
    _ _ stronglyMeasurable_condExp.measurable (recruitmentGain_adapted Z hZ i.val).measurable
  simpa only [recruitmentGain, dite_eq_left i.isLt] using recruitment_actual_conditional_gain P μ Z hZ hl hi i

theorem recruitment_initial_Snell_value
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (hN : 3 ≤ N) :
    snellBackwardValue P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N-1) 0 =
      fun _ => recruitmentContinuation N 1 := by
  classical
  rw [recruitment_actual_Snell_envelope P μ Z hZ hl hi 0 (by omega),
    recruitmentExplicitSnell, dite_eq_left (by omega : 0<N)]
  funext ω
  have hr : recruitmentRelativeRank Z ⟨0,by omega⟩ ω=0 := by
    apply Fin.ext
    simp [recruitmentRelativeRank,recruitmentRelativeRankZero]
  simpa only [recruitmentRankSnellValue, hr, Set.indicator_of_mem, mem_ofPred_eq,
    mul_one, Nat.cast_zero, zero_add] using max_eq_right (recruitmentContinuation_reject_first N hN).le

theorem recruitment_full_source_theorem
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (hN : 3 ≤ N) :
    let F := recruitmentRankFiltration Z hZ
    let Tstar := snellFirstContactTime P F (recruitmentGain Z) (N-1)
    (∀ i : Fin N, P[{ω | recruitmentAbsoluteRankZero Z i ω=0}.indicator (fun _ => (1 : ℝ)) | F i.val] =
      recruitmentGain Z i.val) ∧
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ N ∧
      Tstar=recruitmentThresholdStop Z m ∧
      (∀ ω, ((Tstar ω+1 : ℕ) : WithTop ℕ)=
        min (N : WithTop ℕ) (sInf (recruitmentRecordArrivalTimes Z m ω))) ∧
      (∀ ω, Tstar ω < N) ∧
      (∀ n, MeasurableSet[F n] {ω | Tstar ω ≤ n}) ∧
      P.real (recruitmentSuccessEvent Z Tstar)=recruitmentSuccessFormula N m ∧
      (∀ T : Ω → ℕ, (∀ n, MeasurableSet[F n] {ω | T ω ≤ n}) → (∀ ω, T ω < N) →
        P.real (recruitmentSuccessEvent Z T) ≤ P.real (recruitmentSuccessEvent Z Tstar)) := by
  classical
  dsimp only
  let F := recruitmentRankFiltration Z hZ
  let Tstar := snellFirstContactTime P F (recruitmentGain Z) (N-1)
  have ha : ∀ n, n ≤ N-1 → StronglyMeasurable[F n] (recruitmentGain Z n) :=
    fun n _ => recruitmentGain_adapted Z hZ n
  have hint : ∀ n, n ≤ N-1 → Integrable (recruitmentGain Z n) P :=
    fun n _ => recruitmentGain_integrable P Z hZ n
  have hopt := snell_first_contact_optimal P F (recruitmentGain Z) (N-1) ha hint
  have hstop := snellFirstContactTime_isStoppingTime P F (recruitmentGain Z) (N-1) ha hint
  have hbound : ∀ ω, Tstar ω < N := by
    intro ω
    have hb : Tstar ω ≤ N-1 := Nat.find_min' _ (by
      rw [snellBackwardValue_eq_after P F (recruitmentGain Z) (N-1) (N-1) le_rfl])
    omega
  obtain ⟨m,hm,hmN,hthreshold⟩ := recruitment_threshold_exists N hN
  have hthreshold' : ∀ n : ℕ, 1 ≤ n → n ≤ N → (recruitmentContinuation N n ≤ (n : ℝ)/N ↔ m ≤ n) := hthreshold
  have ht := recruitment_first_contact_is_threshold P μ Z hZ hl hi m (by omega) hthreshold'
  have hval : P.real (recruitmentSuccessEvent Z Tstar)=recruitmentSuccessFormula N m := by
    rw [recruitment_stopped_success_integral P μ Z hZ hl hi Tstar hstop hbound, hopt.1,
      recruitment_initial_Snell_value P μ Z hZ hl hi hN]
    simpa using recruitment_continuation_success_formula N m hm hmN hthreshold'
  refine ⟨recruitment_conditional_gain_pointwise P μ Z hZ hl hi, m,hm,hmN,ht,?_,hbound,hstop,hval,?_⟩
  · intro ω
    rw [ht]
    exact recruitment_threshold_stop_infimum Z m (by omega) ω
  · intro T hs hb
    rw [recruitment_stopped_success_integral P μ Z hZ hl hi T hs hb,
      recruitment_stopped_success_integral P μ Z hZ hl hi Tstar hstop hbound]
    rw [hopt.1]
    exact (hopt.2.2 T hs (fun ω => by have := hb ω; omega)).2

end ProSto.Martingales
