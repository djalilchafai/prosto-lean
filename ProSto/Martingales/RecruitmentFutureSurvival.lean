import ProSto.Martingales.RecruitmentRankFiltration
import ProSto.Martingales.RecruitmentTelescopingProducts

/-! The actual future-record survival probability in the source gain. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

def recruitmentFutureSurvival {Ω : Type*} {N : ℕ} (Z : Fin N → Ω → ℝ) (n : ℕ) : Set Ω :=
  ⋂ j : Fin N, if n < j.val then {ω | recruitmentRelativeRank Z j ω≠0} else Set.univ

theorem recruitment_nonrecord_probability
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (j : Fin N) :
    P.real {ω | recruitmentRelativeRank Z j ω≠0}=(j.val : ℝ)/(j.val+1) := by
  have hz : P.real {ω | recruitmentRelativeRank Z j ω=0} = 1/(j.val+1) := by
    have hh := (recruitment_relative_rank_marginal_law P μ Z hZ hl hi j).measureReal_eq (p := fun x => x=0)
      (measurableSet_eq_fun measurable_id measurable_const)
    change P.real {ω | recruitmentRelativeRank Z j ω=0} =
      ((PMF.uniformOfFintype (Fin (j.val+1))).toMeasure {0}).toReal at hh
    simpa [Measure.real, Set.mem_singleton_iff, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_add, ENNReal.toReal_one, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one, one_div] using hh
  have hc := measureReal_compl (μ := P) (s := {ω | recruitmentRelativeRank Z j ω=0})
    (measurableSet_eq_fun (recruitmentRelativeRank_measurable Z hZ j) measurable_const)
  change P.real {ω | recruitmentRelativeRank Z j ω≠0} = _ at hc
  rw [hc, probReal_univ, hz]
  have hpos : (0 : ℝ)<j.val+1 := by positivity
  field_simp
  <;> ring

theorem recruitment_future_survival_probability
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (n : ℕ) (hn : n<N) :
    P.real (recruitmentFutureSurvival Z n)=(n+1 : ℝ)/N := by
  classical
  have hh := (recruitment_relative_rank_independent P μ Z hZ hl hi).meas_iInter
    (s := fun j => if n < j.val then {ω | recruitmentRelativeRank Z j ω≠0} else Set.univ)
    (fun j => by
      split_ifs
      · exact (measurableSet_eq_fun (comap_measurable _) measurable_const).compl
      · exact MeasurableSet.univ)
  change P (recruitmentFutureSurvival Z n)=_ at hh
  have hr := congrArg ENNReal.toReal hh
  simp only [ENNReal.toReal_prod, apply_ite, Measure.real, measure_univ, ENNReal.toReal_one] at hr
  change P.real (recruitmentFutureSurvival Z n)=_ at hr
  rw [hr]
  change (∏ j : Fin N, if n < j.val then P.real {ω | recruitmentRelativeRank Z j ω≠0} else 1) = _
  simp_rw [recruitment_nonrecord_probability P μ Z hZ hl hi]
  have ht := recruitment_survival_product (n+1) N (Nat.succ_pos n) hn
  rw [← Fin.prod_univ_eq_prod_range] at ht
  convert ht using 1
  · apply Finset.prod_congr rfl
    intro j _
    simp only [Nat.succ_le_iff]
  · push_cast
    rfl

end ProSto.Martingales
