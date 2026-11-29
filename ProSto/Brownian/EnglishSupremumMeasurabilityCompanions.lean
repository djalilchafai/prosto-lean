import ProSto.Brownian.EnglishHittingContinuousMeasurability

/-! Isolated D15 companions: actual supremum AE measurability; raw
measurability for everywhere-continuous paths; and the printed completion
hypothesis for raw adaptedness. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

theorem source_pathSupremum_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => B s ω)) (t : ℝ≥0) :
    AEMeasurable (pathSupremum (B := B) t) P := by
  classical
  obtain ⟨N,hsub,hN,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let V := fun s ω => if ω∈N then (0 : ℝ) else B s ω
  have hmV (s : ℝ≥0) : Measurable (V s) := measurable_const.ite hN (hm s)
  have hcV (ω : Ω) : Continuous (fun s => V s ω) := by
    by_cases hω : ω∈N
    · simpa only [V,ite_eq_left hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
    · have hh : Continuous (fun s => B s ω) := by
        by_contra hn
        exact hω (hsub hn)
      simpa only [V,ite_eq_right hω] using hh
  apply (source_pathSupremum_measurable_of_continuous V hmV hcV t).aemeasurable.congr
  have hn : ∀ᵐ ω ∂P, ω∉N := ae_iff.mpr (by simpa using hnull)
  filter_upwards [hn] with ω hω
  simp only [pathSupremum,V,ite_eq_right hω]

theorem supremum_source_measurable_good_event {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => B s ω)) :
    ∃ C : Set Ω, MeasurableSet C ∧ P C=1 ∧
      (∀ ω∈C, Continuous (fun s => B s ω)) ∧
      (∀ t : ℝ≥0, ∀ x : ℝ,
        C∩{ω | x≤pathSupremum (B := B) t ω}=C∩{ω | x≤ sourceRationalPathSup B t ω}) := by
  classical
  obtain ⟨N,hsub,hN,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  have hgood (ω : Ω) (hω : ω∈Nᶜ) : Continuous (fun s => B s ω) := by
    by_contra hn
    exact hω (hsub hn)
  refine ⟨Nᶜ,hN.compl,?_,hgood,?_⟩
  · rw [prob_compl_eq_one_sub hN,hnull,tsub_zero]
  · intro t x
    ext ω
    by_cases hω : ω∈Nᶜ
    · simp only [mem_inter_iff,mem_ofPred_eq,hω,true_and,
        sourceRationalPathSup_eq B t ω (hgood ω hω)]
    · simp only [mem_inter_iff,hω,false_and]

theorem french_completed_supremum_source_companion {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (hcomplete : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable[F t] (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => B s ω)) (t : ℝ≥0) :
    Measurable[F t] (pathSupremum (B := B) t) ∧ Measurable (pathSupremum (B := B) t) := by
  have ha := brownian_pathSupremum_adapted P F hcomplete B hm hc t
  exact ⟨ha,ha.mono (F.le t) le_rfl⟩
end ProSto.Brownian
