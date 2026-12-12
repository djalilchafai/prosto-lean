import ProSto.Brownian.ItoSourceLocalSimultaneousAgreement

/-! A continuous everywhere finite energy clock in the explicitly null-
augmented filtration, agreeing with the actual adapted source clock on
one full event. The untruncated integral remains adapted to the original
filtration; this augmentation is confined to localizing stopping times. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem sourceIto_localizing_energy_clock_exists
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    ∃ A : ℝ≥0 → Ω → ℝ,
      StronglyAdapted (brownianNullAugmentedFiltration P F) A ∧
      (∀ ω, Continuous (fun t => A t ω)) ∧ (∀ ω, Monotone (fun t => A t ω)) ∧
      (∀ ω, A 0 ω=0) ∧
      (∀ᵐ ω ∂P, ∀ t, ENNReal.ofReal (A t ω)=sourceItoLocalEnergy H t ω) := by
  classical
  have hgoodAE := (sourceItoRealEnergy_continuous_ae P H hc).and
    ((sourceItoRealEnergy_monotone_ae P H hc).and (sourceItoLocalEnergy_source_ae P H hc))
  obtain ⟨N,hsub,hN,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hgoodAE)
  let C : Set Ω := Nᶜ
  have hC : MeasurableSet C := hN.compl
  have hCAE : ∀ᵐ ω ∂P, ω ∈ C := by
    apply ae_iff.mpr
    have he : {ω : Ω | ¬ ω ∈ C}=N := by ext ω; simp only [C,mem_compl_iff,not_not,mem_ofPred_eq]
    rw [he]
    exact hnull
  have hgood (ω : Ω) (hω : ω ∈ C) :
      Continuous (fun t => sourceItoRealEnergy H t ω) ∧
      Monotone (fun t => sourceItoRealEnergy H t ω) ∧
      ∀ T : ℝ≥0, sourceItoLocalEnergy H T ω=itoSourcePathwiseEnergy H T ω ∧ sourceItoLocalEnergy H T ω < ∞ := by
    by_contra hb
    exact hω (hsub hb)
  let F' := brownianNullAugmentedFiltration P F
  have hC0 : MeasurableSet[F' 0] C := by
    refine ⟨hC,univ,MeasurableSet.univ,?_⟩
    filter_upwards [hCAE] with ω hω
    simp only [hω,mem_univ]
  let A (t : ℝ≥0) (ω : Ω) : ℝ := if ω ∈ C then sourceItoRealEnergy H t ω else 0
  have hAA : StronglyAdapted F' A := by
    intro t
    have hCt := F'.mono (bot_le : (0 : ℝ≥0) ≤ t) C hC0
    have ha := (sourceItoRealEnergy_adapted F H hH t).mono (brownianNullAugmentedFiltration_base_le P F t) le_rfl
    exact (ha.ite hCt measurable_const).stronglyMeasurable
  refine ⟨A,hAA,?_,?_,?_,?_⟩
  · intro ω
    by_cases hω : ω ∈ C
    · simpa only [A,ite_eq_left hω] using (hgood ω hω).1
    · simpa only [A,ite_eq_right hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  · intro ω
    by_cases hω : ω ∈ C
    · simpa only [A,ite_eq_left hω] using (hgood ω hω).2.1
    · intro s t hst
      simp only [A,ite_eq_right hω,le_refl]
  · intro ω
    simp only [A,sourceItoRealEnergy_zero,ite_self]
  · filter_upwards [hCAE] with ω hω t
    simp only [A,ite_eq_left hω,sourceItoRealEnergy]
    exact ENNReal.ofReal_toReal ((hgood ω hω).2.2 t).2.ne

end
end ProSto.Brownian
