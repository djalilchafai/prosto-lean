import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The source conditioning-enlargement property (*), ch-martingales.tex:
2535–2543. Independence of the extra sigma algebra from the variable and the
original conditioning algebra leaves the conditional expectation unchanged.
The proof tests on intersections and extends by the source pi-lambda argument. -/
open MeasureTheory ProbabilityTheory
namespace ProSto.Martingales

theorem iidSource_setIntegral_eq_from_pi
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (m : MeasurableSpace Ω) (hm : m≤mΩ) (C : Set (Set Ω))
    (hgen : m=MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    (f g : Ω→ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hu : (∫ ω, f ω ∂μ) = ∫ ω, g ω ∂μ)
    (hb : ∀ A∈C, (∫ ω in A, f ω ∂μ) = ∫ ω in A, g ω ∂μ) :
    ∀ A, MeasurableSet[m] A → (∫ ω in A, f ω ∂μ) = ∫ ω in A, g ω ∂μ := by
  apply @MeasurableSpace.induction_on_inter Ω m
    (fun A _ => (∫ ω in A, f ω ∂μ) = ∫ ω in A, g ω ∂μ) C hgen hpi
  · simp
  · exact hb
  · intro A hA hEq
    have h₁ := integral_add_compl (hm A hA) hf
    have h₂ := integral_add_compl (hm A hA) hg
    linarith
  · intro A hd hA hEq
    rw [integral_iUnion (fun n=>hm _ (hA n)) hd hf.integrableOn,
      integral_iUnion (fun n=>hm _ (hA n)) hd hg.integrableOn]
    exact tsum_congr hEq

def iidSourceIntersectionSystem {Ω : Type*} (G H : MeasurableSpace Ω) : Set (Set Ω) :=
  {S | ∃ A B, MeasurableSet[G] A ∧ MeasurableSet[H] B ∧ S=A∩B}

theorem iidSourceIntersectionSystem_pi {Ω : Type*} (G H : MeasurableSpace Ω) :
    IsPiSystem (iidSourceIntersectionSystem G H) := by
  rintro S ⟨A,B,hA,hB,rfl⟩ T ⟨A',B',hA',hB',rfl⟩ _
  refine ⟨A∩A',B∩B',hA.inter hA',hB.inter hB',?_⟩
  ext ω
  simp only [Set.mem_inter_iff]
  tauto

theorem iidSourceIntersectionSystem_generates {Ω : Type*} (G H : MeasurableSpace Ω) :
    G⊔H=MeasurableSpace.generateFrom (iidSourceIntersectionSystem G H) := by
  apply le_antisymm
  · apply sup_le
    · intro A hA
      apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨A,Set.univ,hA,MeasurableSet.univ,by simp⟩
    · intro B hB
      apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨Set.univ,B,MeasurableSet.univ,hB,by simp⟩
  · apply MeasurableSpace.generateFrom_le
    rintro S ⟨A,B,hA,hB,rfl⟩
    exact ((show G≤G⊔H from le_sup_left) A hA).inter ((show H≤G⊔H from le_sup_right) B hB)

theorem iidSource_independent_setIntegral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D H : MeasurableSpace Ω) (hD : D≤mΩ) (hH : H≤mΩ) (hInd : Indep D H μ)
    (f : Ω→ℝ) (hf : Integrable f μ) (hfm : StronglyMeasurable[D] f)
    (B : Set Ω) (hB : MeasurableSet[H] B) :
    (∫ ω in B, f ω ∂μ) = μ.real B * ∫ ω, f ω ∂μ := by
  have hi := condExp_indep_eq hD hH hfm hInd
  calc
    (∫ ω in B, f ω ∂μ) = ∫ ω in B, μ[f|H] ω ∂μ := (setIntegral_condExp hH hf hB).symm
    _ = ∫ _ in B, (∫ ω, f ω ∂μ) ∂μ := setIntegral_congr_ae (hH B hB) (hi.mono fun ω h _=>h)
    _ = _ := by simp [smul_eq_mul]

/-- The actual source (*) enlargement lemma. D can be sigma(U) join G;
independence is required only of that actual algebra and the added H. -/
theorem iidSource_condExp_enlargement
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D G H : MeasurableSpace Ω) (hD : D≤mΩ) (hG : G≤D) (hH : H≤mΩ)
    (hInd : Indep D H μ) (U : Ω→ℝ) (hU : Integrable U μ)
    (hUm : StronglyMeasurable[D] U) : μ[U|G⊔H] =ᵐ[μ] μ[U|G] := by
  have hGle : G≤mΩ := hG.trans hD
  have hGH : G⊔H≤mΩ := sup_le hGle hH
  have hceD : StronglyMeasurable[D] μ[U|G] := stronglyMeasurable_condExp.mono hG
  apply (ae_eq_condExp_of_forall_setIntegral_eq hGH hU
    (fun _ _ _=>integrable_condExp.integrableOn) ?_
    ((stronglyMeasurable_condExp.mono (show G≤G⊔H from le_sup_left)).aestronglyMeasurable)).symm
  intro S hS _
  apply iidSource_setIntegral_eq_from_pi (G⊔H) hGH (iidSourceIntersectionSystem G H)
    (iidSourceIntersectionSystem_generates G H) (iidSourceIntersectionSystem_pi G H)
    μ[U|G] U integrable_condExp hU (integral_condExp hGle) ?_ S hS
  rintro _ ⟨A,B,hA,hB,rfl⟩
  have hAm := hGle A hA
  have hAmD := hG A hA
  have hc := iidSource_independent_setIntegral D H hD hH hInd
    (A.indicator μ[U|G]) (integrable_condExp.indicator hAm) (hceD.indicator hAmD) B hB
  have hu := iidSource_independent_setIntegral D H hD hH hInd
    (A.indicator U) (hU.indicator hAm) (hUm.indicator hAmD) B hB
  rw [setIntegral_indicator hAm, integral_indicator hAm, setIntegral_condExp hGle hU hA] at hc
  rw [setIntegral_indicator hAm, integral_indicator hAm] at hu
  simpa only [Set.inter_comm] using hc.trans hu.symm

end ProSto.Martingales
