import ProSto.Martingales.RecruitmentFutureSurvival

/-! The future-survival indicator has deterministic conditional mean given
the actual observed relative-rank filtration. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

def recruitmentFutureRankAlgebra {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ j : Fin N, ⨆ (_ : n < j.val), MeasurableSpace.comap (recruitmentRelativeRank Z j) inferInstance

theorem recruitmentFutureRankAlgebra_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (n : ℕ) :
    recruitmentFutureRankAlgebra Z n ≤ mΩ :=
  iSup_le (fun j => iSup_le (fun _ => (recruitmentRelativeRank_measurable Z hZ j).comap_le))

theorem recruitment_future_survival_measurable {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (n : ℕ) :
    MeasurableSet[recruitmentFutureRankAlgebra Z n] (recruitmentFutureSurvival Z n) := by
  classical
  apply MeasurableSet.iInter
  intro j
  split_ifs with hnj
  · have hm : Measurable[recruitmentFutureRankAlgebra Z n] (recruitmentRelativeRank Z j) :=
      (comap_measurable _).mono (le_iSup_of_le j (le_iSup_of_le hnj le_rfl)) le_rfl
    exact (measurableSet_eq_fun hm (measurable_const (a := (0 : Fin (j.val+1))))).compl
  · exact MeasurableSet.univ

theorem recruitment_future_survival_condExp
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (n : ℕ) (hn : n<N) :
    P[(recruitmentFutureSurvival Z n).indicator (fun _ => (1 : ℝ)) | recruitmentRankFiltration Z hZ n]
      =ᵐ[P] fun _ => (n+1 : ℝ)/N := by
  have hs := recruitment_future_survival_measurable Z n
  have hD := recruitmentFutureRankAlgebra_le Z hZ n
  have hm : StronglyMeasurable[recruitmentFutureRankAlgebra Z n]
      ((recruitmentFutureSurvival Z n).indicator (fun _ => (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hs
  have hc := condExp_indep_eq hD ((recruitmentRankFiltration Z hZ).le n) hm
    (recruitment_future_past_independent P μ Z hZ hl hi n)
  have hint : (∫ ω, (recruitmentFutureSurvival Z n).indicator (fun _ => (1 : ℝ)) ω ∂P)=
      (n+1 : ℝ)/N := by
    rw [integral_indicator (hD _ hs)]
    simpa using recruitment_future_survival_probability P μ Z hZ hl hi n hn
  simpa only [hint] using hc

end ProSto.Martingales
