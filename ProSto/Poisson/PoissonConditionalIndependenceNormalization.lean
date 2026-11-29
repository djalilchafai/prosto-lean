import ProSto.Poisson.SourcePoissonConditionalPast

/-! Elementary normalization of the derived raw restricted-path identities.
The source theorem supplies these identities from the original waits; this
lemma only performs conditional-measure algebra and sigma-field independence. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poisson_conditional_independence_of_restricted_maps
    {Ω B : Type*} (mS : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [MeasurableSpace B]
    (P : Measure Ω) [IsProbabilityMeasure P] (hmS : mS ≤ mΩ)
    (C : Set Ω) (_hC : MeasurableSet C) (f : Ω → B) (hf : Measurable f) (ν : Measure B)
    (hraw : ∀ A : Set Ω, MeasurableSet[mS] A →
      (P.restrict (A ∩ C)).map f = P (A ∩ C) • ν) (hpos : P C ≠ 0) :
    HasLaw f ν (ProbabilityTheory.cond P C) ∧
      Indep (MeasurableSpace.comap f inferInstance) mS (ProbabilityTheory.cond P C) := by
  let Q := ProbabilityTheory.cond P C
  let : IsProbabilityMeasure Q := cond_isProbabilityMeasure hpos
  have hbase : (P.restrict C).map f = P C • ν := by
    simpa only [Set.univ_inter] using hraw Set.univ MeasurableSet.univ
  have hmap : Q.map f = ν := by
    change ((P C)⁻¹ • P.restrict C).map f = ν
    rw [Measure.map_smul _ hf.aemeasurable.restrict,
      hbase, smul_smul, ENNReal.inv_mul_cancel hpos (measure_ne_top P C), one_smul]
  refine ⟨⟨hf.aemeasurable, hmap⟩, ?_⟩
  apply (Indep_iff _ _ Q).mpr
  intro D A hD hA
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hD
  have hAm : MeasurableSet A := hmS _ hA
  have hfactor : P ((f ⁻¹' S) ∩ (A ∩ C)) = P (A ∩ C) * ν S := by
    have he := congrArg (fun μ : Measure B => μ S) (hraw A hA)
    rw [Measure.map_apply hf hS, Measure.restrict_apply (hS.preimage hf), Measure.smul_apply] at he
    exact he
  have hSmap : Q (f ⁻¹' S) = ν S := by
    rw [← Measure.map_apply hf hS, hmap]
  rw [hSmap]
  change ((P C)⁻¹ • P.restrict C) ((f ⁻¹' S) ∩ A) = ν S * ((P C)⁻¹ • P.restrict C) A
  rw [Measure.smul_apply, Measure.restrict_apply ((hS.preimage hf).inter hAm),
    Measure.smul_apply, Measure.restrict_apply hAm, Set.inter_assoc, hfactor]
  simp only [smul_eq_mul]
  ring

end ProSto.Poisson
