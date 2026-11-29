import ProSto.Brownian.EnglishHittingContinuousMeasurability

/-! D12 labelled source companions. Nonnegative levels use the supremum;
negative levels use the infimum. Completion is explicit for raw stopping. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

theorem hitting_source_measurable_good_event {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => B s ω)) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    ∃ C : Set Ω, MeasurableSet C ∧ P C=1 ∧
      (∀ ω∈C, Continuous (fun s => B s ω) ∧ B 0 ω=0) ∧
      (∀ a : ℝ, 0≤a → ∀ t : ℝ≥0,
        C∩{ω | brownianLevelHittingTime B a ω≤t}=C∩{ω | a≤ sourceRationalPathSup B t ω}) ∧
      (∀ a : ℝ, a≤0 → ∀ t : ℝ≥0,
        C∩{ω | brownianLevelHittingTime B a ω≤t}=C∩{ω | sourceRationalPathInf B t ω≤a}) := by
  classical
  have hh : ∀ᵐ ω ∂P, Continuous (fun s => B s ω) ∧ B 0 ω=0 := hc.and h0
  obtain ⟨N,hsub,hN,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hh)
  have hgood (ω : Ω) (hω : ω∈Nᶜ) : Continuous (fun s => B s ω) ∧ B 0 ω=0 := by
    by_contra hn
    exact hω (hsub hn)
  refine ⟨Nᶜ,hN.compl,?_,hgood,?_,?_⟩
  · rw [prob_compl_eq_one_sub hN,hnull,tsub_zero]
  · intro a ha t
    ext ω
    by_cases hω : ω∈Nᶜ
    · simp only [mem_inter_iff,mem_ofPred_eq,hω,true_and]
      exact source_hit_nonnegative_iff_rational_sup B a ha t ω (hgood ω hω).1 (hgood ω hω).2
    · simp only [mem_inter_iff,hω,false_and]
  · intro a ha t
    ext ω
    by_cases hω : ω∈Nᶜ
    · simp only [mem_inter_iff,mem_ofPred_eq,hω,true_and]
      exact source_hit_nonpositive_iff_rational_inf B a ha t ω (hgood ω hω).1 (hgood ω hω).2
    · simp only [mem_inter_iff,hω,false_and]

theorem hitting_source_level_zero {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (h0 : B 0 ω=0) : brownianLevelHittingTime B 0 ω=0 := by
  exact le_antisymm (brownianLevelHittingTime_le_of_hit B 0 ω 0 h0) zero_le

theorem hitting_source_negative_level_zero_horizon {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ha : a<0) (ω : Ω)
    (hc : Continuous (fun s => B s ω)) (h0 : B 0 ω=0) :
    ¬ brownianLevelHittingTime B a ω≤(0 : ℝ≥0) ∧ a≤ sourceRationalPathSup B 0 ω := by
  constructor
  · intro hh
    obtain ⟨s,hs,he⟩ := (brownianLevelHittingTime_le_iff B a ω 0 hc).mp hh
    have hs0 : s=0 := le_antisymm hs zero_le
    rw [hs0,h0] at he
    exact (ne_of_lt ha) he.symm
  · rw [sourceRationalPathSup_eq B 0 ω hc]
    simpa [pathSupremum,h0] using ha.le

theorem completed_good_event_in_every_past {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (hcomplete : BrownianCompleteFiltration P F) (C : Set Ω)
    (hC : MeasurableSet C) (hprob : P C=1) (t : ℝ≥0) : MeasurableSet[F t] C := by
  have hnull : P Cᶜ=0 := by rw [prob_compl_eq_one_sub hC,hprob,tsub_self]
  have hm0 := (hcomplete Cᶜ hnull).compl
  exact F.mono (show (0 : ℝ≥0)≤t from zero_le) C (by simpa only [compl_compl] using hm0)

theorem hitting_negation_symmetry {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    brownianLevelHittingTime (fun t ω => -B t ω) (-a) ω = brownianLevelHittingTime B a ω := by
  have he : {t : ℝ≥0 | -B t ω = -a}={t : ℝ≥0 | B t ω=a} := by
    ext t
    exact neg_inj
  have hn : ({t : ℝ≥0 | -B t ω = -a}).Nonempty ↔ ({t : ℝ≥0 | B t ω=a}).Nonempty := by
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t,neg_injective ht⟩
    · rintro ⟨t,ht⟩
      exact ⟨t,congrArg Neg.neg ht⟩
  unfold brownianLevelHittingTime
  rw [propext hn,he]

theorem french_completed_hitting_source_companion {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (hcomplete : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable[F t] (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => B s ω)) (a : ℝ) :
    Measurable (brownianLevelHittingTime B a) ∧ IsStoppingTime F (brownianLevelHittingTime B a) :=
  ⟨brownianLevelHittingTime_measurable P F hcomplete B hm hc a,
    brownianLevelHittingTime_isStoppingTime P F hcomplete B hm hc a⟩
end ProSto.Brownian
