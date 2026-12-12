import ProSto.Brownian.BrownianNullAugmentedFiltration

/-! Fully continuous versions used internally for stopping inequalities.
Only a measurable null cover is adjoined to the original past; ambient
measure completeness is not assumed. Original-space process construction
and adaptation are kept separate from this internal comparison. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem itoSource_null_augmented_continuous_pair
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M A : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M F P) (hA : StronglyAdapted F A)
    (hQ : Martingale (fun t ω => (M t ω)^2-A t ω) F P)
    (hMC : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hAC : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (hMono : ∀ᵐ ω ∂P, Monotone (fun t => A t ω))
    (hM0 : ∀ ω, M 0 ω=0) (hA0 : ∀ ω, A 0 ω=0) :
    ∃ M' A' : ℝ≥0 → Ω → ℝ,
      Martingale M' (brownianNullAugmentedFiltration P F) P ∧
      StronglyAdapted (brownianNullAugmentedFiltration P F) A' ∧
      Martingale (fun t ω => (M' t ω)^2-A' t ω) (brownianNullAugmentedFiltration P F) P ∧
      (∀ ω, Continuous (fun t => M' t ω)) ∧ (∀ ω, Continuous (fun t => A' t ω)) ∧
      (∀ ω, Monotone (fun t => A' t ω)) ∧
      (∀ ω, M' 0 ω=0 ∧ A' 0 ω=0) ∧
      (∀ᵐ ω ∂P, ∀ t, M' t ω=M t ω ∧ A' t ω=A t ω) := by
  classical
  have hgoodAE := hMC.and (hAC.and hMono)
  obtain ⟨N,hsub,hN,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hgoodAE)
  let C : Set Ω := Nᶜ
  have hC : MeasurableSet C := hN.compl
  have hCAE : ∀ᵐ ω ∂P, ω ∈ C := by
    apply ae_iff.mpr
    have he : {ω : Ω | ¬ ω ∈ C}=N := by
      ext ω
      simp only [C,mem_compl_iff,not_not,mem_ofPred_eq]
    rw [he]
    exact hnull
  have hgood (ω : Ω) (hω : ω ∈ C) : Continuous (fun t => M t ω) ∧
      Continuous (fun t => A t ω) ∧ Monotone (fun t => A t ω) := by
    by_contra hb
    exact hω (hsub hb)
  let F' := brownianNullAugmentedFiltration P F
  have hC0 : MeasurableSet[F' 0] C := by
    refine ⟨hC,univ,MeasurableSet.univ,?_⟩
    filter_upwards [hCAE] with ω hω
    simp only [hω,mem_univ]
  let M' (t : ℝ≥0) (ω : Ω) : ℝ := if ω ∈ C then M t ω else 0
  let A' (t : ℝ≥0) (ω : Ω) : ℝ := if ω ∈ C then A t ω else 0
  have hMA : StronglyAdapted F' M' := by
    intro t
    have hCt := F'.mono (bot_le : (0 : ℝ≥0) ≤ t) C hC0
    have hm := (hM.stronglyAdapted t).mono (brownianNullAugmentedFiltration_base_le P F t)
    exact (hm.measurable.ite hCt measurable_const).stronglyMeasurable
  have hAA : StronglyAdapted F' A' := by
    intro t
    have hCt := F'.mono (bot_le : (0 : ℝ≥0) ≤ t) C hC0
    have ha := (hA t).mono (brownianNullAugmentedFiltration_base_le P F t)
    exact (ha.measurable.ite hCt measurable_const).stronglyMeasurable
  have hAgree : ∀ᵐ ω ∂P, ∀ t, M' t ω=M t ω ∧ A' t ω=A t ω := by
    filter_upwards [hCAE] with ω hω t
    simp only [M',A',ite_eq_left hω,and_self]
  have hMM : Martingale M' F' P :=
    (brownianNullAugmentedFiltration_martingale P F M hM).congr hMA
      (fun t => hAgree.mono (fun ω hω => (hω t).1.symm))
  have hQQ : Martingale (fun t ω => (M' t ω)^2-A' t ω) F' P := by
    have hadapt : StronglyAdapted F' (fun t ω => (M' t ω)^2-A' t ω) :=
      fun t => ((hMA t).measurable.pow_const 2 |>.sub (hAA t).measurable).stronglyMeasurable
    apply (brownianNullAugmentedFiltration_martingale P F _ hQ).congr hadapt
    intro t
    filter_upwards [hAgree] with ω hω
    rw [(hω t).1,(hω t).2]
  refine ⟨M',A',hMM,hAA,hQQ,?_,?_,?_,?_,hAgree⟩
  · intro ω
    by_cases hω : ω ∈ C
    · simpa only [M',ite_eq_left hω] using (hgood ω hω).1
    · simpa only [M',ite_eq_right hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  · intro ω
    by_cases hω : ω ∈ C
    · simpa only [A',ite_eq_left hω] using (hgood ω hω).2.1
    · simpa only [A',ite_eq_right hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  · intro ω
    by_cases hω : ω ∈ C
    · simpa only [A',ite_eq_left hω] using (hgood ω hω).2.2
    · intro s t hst
      simp only [A',ite_eq_right hω,le_refl]
  · intro ω
    simp only [M',A',hM0,hA0,ite_self,and_self]

end
end ProSto.Brownian
