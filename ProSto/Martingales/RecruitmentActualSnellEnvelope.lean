import ProSto.Martingales.RecruitmentSnellConditionalStep
import ProSto.Martingales.SnellSourceTheorem

/-! The actual backward Snell envelope equals the source's explicit values.
Coordinate n represents source time n+1; horizon N-1 represents source N. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

def recruitmentGain {Ω : Type*} {N : ℕ} (Z : Fin N → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  if h : n<N then
    fun ω => ((n+1 : ℝ)/N)*{ω | recruitmentRelativeRank Z ⟨n,h⟩ ω=0}.indicator (fun _ => (1 : ℝ)) ω
  else fun _ => 0

def recruitmentExplicitSnell {Ω : Type*} {N : ℕ} (Z : Fin N → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  if h : n<N then recruitmentRankSnellValue Z ⟨n,h⟩ (recruitmentContinuation N (n+1)) else fun _ => 0

theorem recruitmentGain_nonnegative {Ω : Type*} {N : ℕ} (Z : Fin N → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0≤recruitmentGain Z n ω := by
  classical
  unfold recruitmentGain
  split_ifs
  · exact mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg N))
      (Set.indicator_nonneg (fun _ _ => by positivity) ω)
  · rfl

theorem recruitmentGain_adapted {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (n : ℕ) :
    StronglyMeasurable[recruitmentRankFiltration Z hZ n] (recruitmentGain Z n) := by
  classical
  unfold recruitmentGain
  split_ifs with hn
  · exact (stronglyMeasurable_const.indicator (measurableSet_eq_fun
      (recruitment_rank_measurable_past Z hZ ⟨n,hn⟩ n le_rfl)
      (measurable_const (a := (0 : Fin (n+1)))))).const_mul _
  · exact stronglyMeasurable_const

theorem recruitmentGain_integrable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin N → Ω → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (n : ℕ) : Integrable (recruitmentGain Z n) P := by
  classical
  unfold recruitmentGain
  split_ifs with hn
  · exact ((integrable_const (1 : ℝ)).indicator (measurableSet_eq_fun
      (recruitmentRelativeRank_measurable Z hZ ⟨n,hn⟩)
      (measurable_const (a := (0 : Fin (n+1)))))).const_mul _
  · exact integrable_const _

theorem recruitmentExplicitSnell_condExp
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (n : ℕ) (hn : n+1<N) :
    P[recruitmentExplicitSnell Z (n+1)|recruitmentRankFiltration Z hZ n] =
      fun _ => recruitmentContinuation N (n+1) := by
  rw [recruitmentExplicitSnell, dite_eq_left hn]
  have h := recruitment_future_Snell_condExp_pointwise P μ Z hZ hl hi n ⟨n+1,hn⟩
    (Nat.lt_succ_self n) (recruitmentContinuation N (n+1+1)) (recruitmentContinuation_nonnegative _ _)
  rw [h]
  funext ω
  exact (recruitmentContinuation_eq_before N (n+1) hn).symm

theorem recruitment_actual_Snell_envelope
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (n : ℕ) (hn : n<N) :
    snellBackwardValue P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N-1) n =
      recruitmentExplicitSnell Z n := by
  by_cases hb : n<N-1
  · rw [snellBackwardValue_eq_before P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N-1) n hb,
      recruitment_actual_Snell_envelope P μ Z hZ hl hi (n+1) (by omega),
      recruitmentExplicitSnell_condExp P μ Z hZ hl hi n (by omega),
      recruitmentExplicitSnell, dite_eq_left hn, recruitmentGain, dite_eq_left hn]
    rfl
  · have he : n=N-1 := by omega
    have hn1 : N≤n+1 := by omega
    rw [snellBackwardValue_eq_after P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N-1) n (by omega),
      ← he, recruitmentExplicitSnell, dite_eq_left hn, recruitmentContinuation_eq_after N (n+1) hn1]
    funext ω
    simpa only [recruitmentGain, dite_eq_left hn, recruitmentRankSnellValue] using
      (max_eq_left (recruitmentGain_nonnegative Z n ω)).symm
termination_by N-1-n
decreasing_by omega

end ProSto.Martingales
