import ProSto.Martingales.RecruitmentActualRanks

/-! Rank variables and the source observation filtration are genuine raw
measurable random variables, including null tie configurations. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

theorem recruitment_filter_card_measurable
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (p : I → Ω → Prop)
    [∀ i ω, Decidable (p i ω)] (hp : ∀ i, MeasurableSet {ω | p i ω}) :
    Measurable (fun ω => (Finset.univ.filter (fun i => p i ω)).card) := by
  classical
  have he : (fun ω => (Finset.univ.filter (fun i => p i ω)).card) =
      (fun ω => ∑ i : I, if p i ω then (1 : ℕ) else 0) := by
    funext ω
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [he]
  exact Finset.measurable_sum _ (fun i _ => Measurable.ite (hp i) measurable_const measurable_const)

theorem recruitmentRelativeRankZero_measurable
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (Z : Fin N → Ω → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (i : Fin N) : Measurable (recruitmentRelativeRankZero Z i) :=
  recruitment_filter_card_measurable _ (fun j => measurableSet_lt (hZ i) (hZ ⟨j.val,j.isLt.trans i.isLt⟩))

theorem recruitmentAbsoluteRankZero_measurable
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (Z : Fin N → Ω → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (i : Fin N) : Measurable (recruitmentAbsoluteRankZero Z i) :=
  recruitment_filter_card_measurable _ (fun j => measurableSet_lt (hZ i) (hZ j))

theorem recruitmentRelativeRank_measurable
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (Z : Fin N → Ω → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (i : Fin N) : Measurable (recruitmentRelativeRank Z i) := by
  apply measurable_to_countable'
  intro a
  have he : (recruitmentRelativeRank Z i) ⁻¹' {a} = {ω | recruitmentRelativeRankZero Z i ω=a.val} := by
    ext ω
    exact Fin.ext_iff
  rw [he]
  exact measurableSet_eq_fun (recruitmentRelativeRankZero_measurable Z hZ i) measurable_const

theorem recruitmentAbsoluteRank_measurable
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (Z : Fin N → Ω → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (i : Fin N) : Measurable (recruitmentAbsoluteRank Z i) := by
  apply measurable_to_countable'
  intro a
  have he : (recruitmentAbsoluteRank Z i) ⁻¹' {a} = {ω | recruitmentAbsoluteRankZero Z i ω=a.val} := by
    ext ω
    exact Fin.ext_iff
  rw [he]
  exact measurableSet_eq_fun (recruitmentAbsoluteRankZero_measurable Z hZ i) measurable_const

end ProSto.Martingales
