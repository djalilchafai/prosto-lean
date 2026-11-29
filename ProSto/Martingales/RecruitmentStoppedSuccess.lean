import ProSto.Martingales.RecruitmentActualSnellEnvelope

/-! The source finite stopping identity P(A_T=1)=E(X_T), derived from actual
scores and the actual rank observation filtration. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

def recruitmentSuccessEvent {Ω : Type*} {N : ℕ} (Z : Fin N → Ω → ℝ) (T : Ω → ℕ) : Set Ω :=
  {ω | ∃ j : Fin N, T ω=j.val ∧ recruitmentAbsoluteRankZero Z j ω=0}

theorem recruitment_sampled_finite_sum {Ω : Type*} {N : ℕ}
    (H : ℕ → Ω → ℝ) (T : Ω → ℕ) (hT : ∀ ω, T ω<N) (ω : Ω) :
    H (T ω) ω = ∑ j : Fin N, {ω | T ω=j.val}.indicator (H j.val) ω := by
  classical
  symm
  rw [Finset.sum_eq_single ⟨T ω,hT ω⟩]
  · simp
  · intro j _ hj
    have hne : T ω≠j.val := fun he => hj (Fin.ext he.symm)
    simp [hne]
  · simp

theorem recruitment_success_indicator_sum {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (T : Ω → ℕ) (hT : ∀ ω, T ω<N) (ω : Ω) :
    (recruitmentSuccessEvent Z T).indicator (fun _ => (1 : ℝ)) ω =
      ∑ j : Fin N, {ω | T ω=j.val}.indicator
        ({ω | recruitmentAbsoluteRankZero Z j ω=0}.indicator (fun _ => (1 : ℝ))) ω := by
  classical
  have he : ω ∈ recruitmentSuccessEvent Z T ↔
      recruitmentAbsoluteRankZero Z ⟨T ω,hT ω⟩ ω=0 := by
    constructor
    · rintro ⟨j,hj,hbest⟩
      have he : j=⟨T ω,hT ω⟩ := Fin.ext hj.symm
      simpa only [he] using hbest
    · intro hb
      exact ⟨⟨T ω,hT ω⟩,rfl,hb⟩
  symm
  calc
    _ = {ξ | recruitmentAbsoluteRankZero Z ⟨T ω,hT ω⟩ ξ=0}.indicator (fun _ => (1 : ℝ)) ω := by
      rw [Finset.sum_eq_single ⟨T ω,hT ω⟩]
      · simp
      · intro j _ hj
        have hne : T ω≠j.val := fun hh => hj (Fin.ext hh.symm)
        simp [hne]
      · simp
    _ = _ := by by_cases hb : recruitmentAbsoluteRankZero Z ⟨T ω,hT ω⟩ ω=0 <;> simp [Set.indicator,he,hb]

theorem recruitment_stopped_success_integral
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P)
    (T : Ω → ℕ) (hstop : ∀ n, MeasurableSet[recruitmentRankFiltration Z hZ n] {ω | T ω≤n})
    (hT : ∀ ω, T ω<N) :
    P.real (recruitmentSuccessEvent Z T) = ∫ ω, recruitmentGain Z (T ω) ω ∂P := by
  classical
  have hslice (j : Fin N) : MeasurableSet[recruitmentRankFiltration Z hZ j.val] {ω | T ω=j.val} := by
    cases hj : j.val with
    | zero => simpa only [hj, Nat.le_zero] using hstop 0
    | succ k =>
      have he : {ω | T ω=j.val}={ω | T ω≤k+1} \ {ω | T ω≤k} := by
        ext ω
        simp only [Set.mem_diff, Set.mem_setOf_eq, hj]
        omega
      rw [hj] at he
      rw [he]
      exact (hstop (k+1)).diff ((recruitmentRankFiltration Z hZ).mono (Nat.le_succ k) _ (hstop k))
  have hsliceA (j : Fin N) : MeasurableSet {ω | T ω=j.val} :=
    (recruitmentRankFiltration Z hZ).le j.val _ (hslice j)
  have hbest (j : Fin N) : Integrable ({ω | recruitmentAbsoluteRankZero Z j ω=0}.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const _).indicator (measurableSet_eq_fun (recruitmentAbsoluteRankZero_measurable Z hZ j)
      (measurable_const (a := (0 : ℕ))))
  have hsucc : MeasurableSet (recruitmentSuccessEvent Z T) := by
    have he : recruitmentSuccessEvent Z T = ⋃ j : Fin N, {ω | T ω=j.val ∧ recruitmentAbsoluteRankZero Z j ω=0} := by ext ω; simp [recruitmentSuccessEvent]
    rw [he]
    exact MeasurableSet.iUnion (fun j => (hsliceA j).inter
      (measurableSet_eq_fun (recruitmentAbsoluteRankZero_measurable Z hZ j) (measurable_const (a := (0 : ℕ)))))
  have hterms (j : Fin N) :
      (∫ ω, {ω | T ω=j.val}.indicator ({ω | recruitmentAbsoluteRankZero Z j ω=0}.indicator (fun _ => (1 : ℝ))) ω ∂P)=
      ∫ ω, {ω | T ω=j.val}.indicator (recruitmentGain Z j.val) ω ∂P := by
    rw [integral_indicator (hsliceA j), integral_indicator (hsliceA j)]
    rw [← setIntegral_condExp ((recruitmentRankFiltration Z hZ).le j.val) (hbest j) (hslice j)]
    apply setIntegral_congr_ae (hsliceA j)
    filter_upwards [recruitment_actual_conditional_gain P μ Z hZ hl hi j] with ω hω _
    simpa only [recruitmentGain, dif_pos j.isLt] using hω
  calc
    P.real (recruitmentSuccessEvent Z T) = ∫ ω, (recruitmentSuccessEvent Z T).indicator (fun _ => (1 : ℝ)) ω ∂P := by simp [integral_indicator hsucc]
    _ = ∫ ω, ∑ j : Fin N, {ω | T ω=j.val}.indicator ({ω | recruitmentAbsoluteRankZero Z j ω=0}.indicator (fun _ => (1 : ℝ))) ω ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall (recruitment_success_indicator_sum Z T hT))
    _ = ∑ j : Fin N, ∫ ω, {ω | T ω=j.val}.indicator ({ω | recruitmentAbsoluteRankZero Z j ω=0}.indicator (fun _ => (1 : ℝ))) ω ∂P :=
      integral_finset_sum _ (fun j _ => (hbest j).indicator (hsliceA j))
    _ = ∑ j : Fin N, ∫ ω, {ω | T ω=j.val}.indicator (recruitmentGain Z j.val) ω ∂P := Finset.sum_congr rfl (fun j _ => hterms j)
    _ = ∫ ω, ∑ j : Fin N, {ω | T ω=j.val}.indicator (recruitmentGain Z j.val) ω ∂P :=
      (integral_finset_sum _ (fun j _ => (recruitmentGain_integrable P Z hZ j.val).indicator (hsliceA j))).symm
    _ = ∫ ω, recruitmentGain Z (T ω) ω ∂P := integral_congr_ae
      (Filter.Eventually.of_forall (fun ω => (recruitment_sampled_finite_sum (recruitmentGain Z) T hT ω).symm))

end ProSto.Martingales
