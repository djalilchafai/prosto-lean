import ProSto.Martingales.RecruitmentFutureConditionalGain
import ProSto.Martingales.RecruitmentBestEvent
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The conditional gain is derived from the original score model. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

theorem recruitment_best_indicator_factorization
    {Ω : Type*} {N : ℕ} (Z : Fin N → Ω → ℝ) (ω : Ω)
    (hinj : Function.Injective (fun i => Z i ω)) (i : Fin N) :
    {ω | recruitmentAbsoluteRankZero Z i ω=0}.indicator (fun _ => (1 : ℝ)) ω =
      {ω | recruitmentRelativeRank Z i ω=0}.indicator (fun _ => (1 : ℝ)) ω *
      (recruitmentFutureSurvival Z i.val).indicator (fun _ => (1 : ℝ)) ω := by
  classical
  have he := recruitment_best_record_future Z ω hinj i
  have hr : recruitmentRelativeRank Z i ω=0 ↔ recruitmentRelativeRankZero Z i ω=0 := by
    simp only [Fin.ext_iff, recruitmentRelativeRank, Fin.val_zero]
  have hf : ω ∈ recruitmentFutureSurvival Z i.val ↔
      ∀ j : Fin N, i<j → recruitmentRelativeRankZero Z j ω≠0 := by
    simp only [recruitmentFutureSurvival, Set.mem_iInter]
    constructor
    · intro h j hij
      have hh := h j
      rw [ite_eq_left (show i.val < j.val from hij)] at hh
      exact fun hz => hh (Fin.ext hz)
    · intro h j
      split_ifs with hij
      · exact fun hz => h j hij (congrArg Fin.val hz)
      · exact Set.mem_univ ω
  have hb : recruitmentAbsoluteRankZero Z i ω=0 ↔
      recruitmentRelativeRank Z i ω=0 ∧ ω ∈ recruitmentFutureSurvival Z i.val :=
    he.trans (and_congr hr.symm hf.symm)
  by_cases hrec : recruitmentRelativeRank Z i ω=0 <;>
    by_cases hsur : ω ∈ recruitmentFutureSurvival Z i.val <;>
    simp [Set.indicator, hrec, hsur, hb]

theorem recruitment_actual_conditional_gain
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (i : Fin N) :
    P[{ω | recruitmentAbsoluteRankZero Z i ω=0}.indicator (fun _ => (1 : ℝ)) |
        recruitmentRankFiltration Z hZ i.val] =ᵐ[P]
      fun ω => ((i.val+1 : ℝ)/N) *
        {ω | recruitmentRelativeRank Z i ω=0}.indicator (fun _ => (1 : ℝ)) ω := by
  classical
  let R : Ω → ℝ := {ω | recruitmentRelativeRank Z i ω=0}.indicator (fun _ => (1 : ℝ))
  let U : Ω → ℝ := (recruitmentFutureSurvival Z i.val).indicator (fun _ => (1 : ℝ))
  have hrec := measurableSet_eq_fun (recruitment_rank_measurable_past Z hZ i i.val le_rfl)
    (measurable_const (a := (0 : Fin (i.val+1))))
  have hR : StronglyMeasurable[recruitmentRankFiltration Z hZ i.val] R :=
    stronglyMeasurable_const.indicator hrec
  have hU : Integrable U P := integrable_const (1 : ℝ) |>.indicator
    ((recruitmentFutureRankAlgebra_le Z hZ i.val) _ (recruitment_future_survival_measurable Z i.val))
  have hbest := measurableSet_eq_fun (recruitmentAbsoluteRankZero_measurable Z hZ i)
    (measurable_const (a := (0 : ℕ)))
  have hfactor : {ω | recruitmentAbsoluteRankZero Z i ω=0}.indicator (fun _ => (1 : ℝ)) =ᵐ[P] R*U := by
    filter_upwards [recruitment_iid_no_ties_ae P μ Z hZ hl hi] with ω hω
    exact recruitment_best_indicator_factorization Z ω hω i
  have hRU : Integrable (R*U) P := ((integrable_const (1 : ℝ)).indicator hbest).congr hfactor
  have hpull := condExp_mul_of_stronglyMeasurable_left hR hRU hU
  have hCE := recruitment_future_survival_condExp P μ Z hZ hl hi i.val i.isLt
  exact (condExp_congr_ae hfactor).trans (hpull.trans (by
    filter_upwards [hCE] with ω hω
    change R ω * P[U|recruitmentRankFiltration Z hZ i.val] ω = _
    rw [hω, mul_comm]))

end ProSto.Martingales
