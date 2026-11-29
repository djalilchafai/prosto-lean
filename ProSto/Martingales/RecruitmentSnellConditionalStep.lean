import ProSto.Martingales.RecruitmentSnellCoordinate
import ProSto.Martingales.RecruitmentObservationFullSupport

/-! Deterministic conditional continuation, including the pointwise version
needed for the source's minimal first-contact time. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

theorem recruitmentRankSnellValue_stronglyMeasurable
    {Ω : Type*} {N : ℕ} (m : MeasurableSpace Ω)
    (Z : Fin N → Ω → ℝ) (j : Fin N) (c : ℝ)
    (hj : Measurable[m] (recruitmentRelativeRank Z j)) :
    StronglyMeasurable[m] (recruitmentRankSnellValue Z j c) := by
  have hr : StronglyMeasurable[m] ({ω | recruitmentRelativeRank Z j ω=0}.indicator (fun _ => (1 : ℝ))) :=
    stronglyMeasurable_const.indicator (measurableSet_eq_fun hj (measurable_const (a := (0 : Fin (j.val+1)))))
  exact (hr.const_mul _).sup stronglyMeasurable_const

theorem recruitment_future_Snell_condExp_ae
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P)
    (n : ℕ) (j : Fin N) (hnj : n<j.val) (c : ℝ) (hc : 0≤c) :
    P[recruitmentRankSnellValue Z j c | recruitmentRankFiltration Z hZ n] =ᵐ[P]
      fun _ => (max ((j.val+1 : ℝ)/N) c+j.val*c)/(j.val+1) := by
  have hR : Measurable[recruitmentFutureRankAlgebra Z n] (recruitmentRelativeRank Z j) :=
    (comap_measurable _).mono (le_iSup_of_le j (le_iSup_of_le hnj le_rfl)) le_rfl
  have hm := recruitmentRankSnellValue_stronglyMeasurable (recruitmentFutureRankAlgebra Z n) Z j c hR
  have h := condExp_indep_eq (recruitmentFutureRankAlgebra_le Z hZ n)
    ((recruitmentRankFiltration Z hZ).le n) hm (recruitment_future_past_independent P μ Z hZ hl hi n)
  simpa only [recruitmentRankSnellValue_integral P μ Z hZ hl hi j c hc] using h

theorem recruitment_future_Snell_condExp_pointwise
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P)
    (n : ℕ) (j : Fin N) (hnj : n<j.val) (c : ℝ) (hc : 0≤c) :
    P[recruitmentRankSnellValue Z j c | recruitmentRankFiltration Z hZ n] =
      fun _ => (max ((j.val+1 : ℝ)/N) c+j.val*c)/(j.val+1) :=
  recruitment_observable_ae_eq_pointwise P μ Z hZ hl hi (recruitmentRankFiltration Z hZ n)
    (recruitmentRankFiltration_le_full_observation Z hZ n) _ _
    stronglyMeasurable_condExp.measurable measurable_const
    (recruitment_future_Snell_condExp_ae P μ Z hZ hl hi n j hnj c hc)

end ProSto.Martingales
