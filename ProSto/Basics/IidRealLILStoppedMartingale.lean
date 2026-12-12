import ProSto.Basics.IidRealLILBoundedOptionalSets
import ProSto.Basics.IidRealLILStoppedAdapted

/-! The actual stopped continuous martingale on the complete auxiliary
filtration. Optional set integrals at the two clipped stops prove the
martingale identity; no stopped-martingale contract is supplied.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian ProSto.Poisson
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_past_event_after_stop {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T)
    (s u : ℝ≥0) (hsu : s ≤ u) (A : Set Ω) (hA : MeasurableSet[F s] A) :
    MeasurableSet[@sourcePoissonStoppingSigma Ω mΩ F (fun ω => min (T ω) (u : ℝ≥0∞))
      (hT.min (isStoppingTime_const F u))] (A ∩ {ω | (s : ℝ≥0∞) < T ω}) := by
  have hE : MeasurableSet[F s] (A ∩ {ω | (s : ℝ≥0∞) < T ω}) := by
    have he : {ω | (s : ℝ≥0∞) < T ω} = {ω | T ω ≤ (s : ℝ≥0∞)}ᶜ := by ext ω; simp
    rw [he]
    exact hA.inter (hT s).compl
  refine ⟨F.le s _ hE, fun r => ?_⟩
  by_cases hsr : s ≤ r
  · exact (F.mono hsr _ hE).inter ((hT.min (isStoppingTime_const F u)) r)
  · have he : (A ∩ {ω | (s : ℝ≥0∞) < T ω}) ∩
        {ω | min (T ω) (u : ℝ≥0∞) ≤ (r : ℝ≥0∞)} = ∅ := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hTs⟩, hmin⟩
      rcases min_le_iff.mp hmin with ht | hu
      · exact (not_lt_of_ge ht) (lt_trans (ENNReal.coe_lt_coe.mpr (lt_of_not_ge hsr)) hTs)
      · have hur : u ≤ r := ENNReal.coe_le_coe.mp hu
        exact hsr (hsu.trans hur)
    rw [he]
    exact @MeasurableSet.empty Ω (F r)

theorem iidRealLIL_stopped_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (hF : BrownianCompleteFiltration P F) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) :
    Martingale (iidRealLILStoppedAt M T) F P := by
  have hm (t : ℝ≥0) : Measurable[F t] (M t) := (hM.stronglyMeasurable t).measurable
  have hstopm (t : ℝ≥0) := iidRealLILStoppedAt_adapted P F hF M hm hc T hT t
  have hint (t : ℝ≥0) : Integrable (iidRealLILStoppedAt M T t) P :=
    (continuousBoundedStopping_integral P F M hM hc _
      (hT.min (isStoppingTime_const F t)) t (fun _ => min_le_right _ _)).1
  refine ⟨fun t => (hstopm t).stronglyMeasurable, ?_⟩
  intro s t hst
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hint t)
  · intro A _ _
    exact (hint s).integrableOn
  · intro A hA _
    let C := A ∩ {ω | T ω ≤ (s : ℝ≥0∞)}
    let E := A ∩ {ω | (s : ℝ≥0∞) < T ω}
    have hAm := F.le s _ hA
    have hCm : MeasurableSet C := hAm.inter (F.le s _ (hT s))
    have hEm : MeasurableSet E := by
      have he : {ω | (s : ℝ≥0∞) < T ω} = {ω | T ω ≤ (s : ℝ≥0∞)}ᶜ := by ext ω; simp
      change MeasurableSet (A ∩ {ω | (s : ℝ≥0∞) < T ω})
      rw [he]
      exact hAm.inter (F.le s _ (hT s)).compl
    have hCE : Disjoint C E := by
      rw [Set.disjoint_left]
      intro ω hC hE
      change ω ∈ A ∧ T ω ≤ (s : ℝ≥0∞) at hC
      change ω ∈ A ∧ (s : ℝ≥0∞) < T ω at hE
      exact (not_lt_of_ge hC.2) hE.2
    have hAeq : A = C ∪ E := by
      ext ω
      simp only [C, E, mem_union, mem_inter_iff, mem_ofPred_eq]
      by_cases h : T ω ≤ (s : ℝ≥0∞)
      · simp [h, not_lt_of_ge h]
      · simp [h, lt_of_not_ge h]
    have hEqC : (∫ ω in C, iidRealLILStoppedAt M T s ω ∂P) =
        ∫ ω in C, iidRealLILStoppedAt M T t ω ∂P := by
      apply setIntegral_congr_fun hCm
      intro ω hω
      change ω ∈ A ∧ T ω ≤ (s : ℝ≥0∞) at hω
      unfold iidRealLILStoppedAt
      rw [min_eq_left hω.2, min_eq_left (hω.2.trans (ENNReal.coe_le_coe.mpr hst))]
    have hEqE : (∫ ω in E, iidRealLILStoppedAt M T s ω ∂P) =
        ∫ ω in E, iidRealLILStoppedAt M T t ω ∂P := by
      have hs := iidRealLIL_bounded_optional_setIntegral P F M hM hc _
        (hT.min (isStoppingTime_const F s)) t (fun _ => (min_le_right _ _).trans (ENNReal.coe_le_coe.mpr hst))
        E (iidRealLIL_past_event_after_stop F T hT s s le_rfl A hA)
      have ht := iidRealLIL_bounded_optional_setIntegral P F M hM hc _
        (hT.min (isStoppingTime_const F t)) t (fun _ => min_le_right _ _)
        E (iidRealLIL_past_event_after_stop F T hT s t hst A hA)
      exact hs.trans ht.symm
    rw [hAeq, setIntegral_union hCE hEm (hint s).integrableOn (hint s).integrableOn,
      setIntegral_union hCE hEm (hint t).integrableOn (hint t).integrableOn, hEqC, hEqE]
  · exact (hstopm s).aestronglyMeasurable

end ProSto.Basics
