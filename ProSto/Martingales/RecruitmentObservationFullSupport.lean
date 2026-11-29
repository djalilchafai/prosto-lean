import ProSto.Martingales.RecruitmentRankFiltration

/-! Every valid full rank code has positive probability. Consequently an
AE equality between observable real functions is a literal pointwise equality.
This controls conditional-expectation versions in the first-contact time. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

theorem recruitmentRankFiltration_le_full_observation
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (n : ℕ) :
    recruitmentRankFiltration Z hZ n ≤
      MeasurableSpace.comap (fun ω i => recruitmentRelativeRank Z i ω) inferInstance := by
  apply iSup_le
  intro i
  apply iSup_le
  intro _
  exact MeasurableSpace.comap_le_comap_pi i

theorem recruitment_observed_null_set_empty
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (A : Set Ω)
    (hA : MeasurableSet[MeasurableSpace.comap (fun ω i => recruitmentRelativeRank Z i ω) inferInstance] A)
    (hnull : P A=0) : A=∅ := by
  classical
  obtain ⟨S,hS,hSA⟩ := hA
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro ω hω
  let a := fun i => recruitmentRelativeRank Z i ω
  have hf : P ((fun ω i => recruitmentRelativeRank Z i ω) ⁻¹' {a})=(N.factorial : ℝ≥0∞)⁻¹ := by
    have h := (recruitment_relative_rank_joint_law P μ Z hZ hl hi).measure_eq
      (p := fun x => x=a) (measurableSet_singleton a)
    change P ((fun ω i => recruitmentRelativeRank Z i ω) ⁻¹' {a})=recruitmentRankProduct N {a} at h
    rw [h,recruitmentRankProduct_singleton]
  have hp : (0 : ℝ≥0∞)<(N.factorial : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by simp)
  have hsub : ((fun ω i => recruitmentRelativeRank Z i ω) ⁻¹' {a}) ⊆ A := by
    intro ξ hξ
    rw [← hSA] at hω ⊢
    change (fun i => recruitmentRelativeRank Z i ξ) ∈ S
    change (fun i => recruitmentRelativeRank Z i ξ)=a at hξ
    rw [hξ]
    exact hω
  have hle : P ((fun ω i => recruitmentRelativeRank Z i ω) ⁻¹' {a}) ≤ P A := measure_mono hsub
  rw [hf,hnull] at hle
  exact (not_le_of_gt hp) hle

theorem recruitment_observable_ae_eq_pointwise
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P)
    (m : MeasurableSpace Ω) (hm : m ≤ MeasurableSpace.comap (fun ω i => recruitmentRelativeRank Z i ω) inferInstance)
    (f g : Ω → ℝ) (hf : Measurable[m] f) (hg : Measurable[m] g) (heq : f =ᵐ[P] g) : f=g := by
  letI : MeasurableSpace Ω := mΩ
  have hnull : P {ω | f ω≠g ω}=0 := ae_iff.mp heq
  have hempty := recruitment_observed_null_set_empty P μ Z hZ hl hi _
    (hm _ (measurableSet_eq_fun hf hg).compl) hnull
  change {ω | f ω≠g ω}=∅ at hempty
  funext ω
  by_contra hn
  have : ω ∈ ({ω | f ω≠g ω} : Set Ω) := hn
  rw [hempty] at this
  exact this

end ProSto.Martingales
