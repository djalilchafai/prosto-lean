import ProSto.Poisson.PoissonConditionalIndependenceNormalization

/-! Normalization for actual almost-everywhere measurable path maps. This
retains the literal source stopping sigma-algebra on an arbitrary ambient
space and does not demand a globally continuous adapted modification. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Brownian

theorem brownian_conditional_independence_of_restricted_maps
    {Ω W : Type*} (mS : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [mW : MeasurableSpace W]
    (P : Measure Ω) [IsProbabilityMeasure P] (hmS : mS ≤ mΩ)
    (C : Set Ω) (hC : MeasurableSet C) (f : Ω → W) (hf : AEMeasurable f P) (ν : Measure W)
    (hraw : ∀ A : Set Ω, MeasurableSet[mS] A →
      (P.restrict (A ∩ C)).map f = P (A ∩ C) • ν) (hpos : P C ≠ 0) :
    HasLaw f ν (ProbabilityTheory.cond P C) ∧
      Indep (MeasurableSpace.comap f inferInstance) mS (ProbabilityTheory.cond P C) := by
  let g := hf.mk f
  have hrawg (A : Set Ω) (hA : MeasurableSet[mS] A) :
      (P.restrict (A ∩ C)).map g = P (A ∩ C) • ν := by
    rw [← Measure.map_congr (ae_restrict_of_ae hf.ae_eq_mk)]
    exact hraw A hA
  have hn := ProSto.Poisson.poisson_conditional_independence_of_restricted_maps
    mS P hmS C hC g hf.measurable_mk ν hrawg hpos
  have hQ : f =ᵐ[ProbabilityTheory.cond P C] g :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_eq hf.ae_eq_mk
  refine ⟨hn.1.congr hQ, ?_⟩
  have hi : @IndepFun Ω W Ω mΩ mW mS g id (ProbabilityTheory.cond P C) := by
    apply (@IndepFun_iff_Indep Ω W Ω mΩ mW mS g id _).mpr
    simpa only [MeasurableSpace.comap_id] using hn.2
  have hi' : @IndepFun Ω W Ω mΩ mW mS f id (ProbabilityTheory.cond P C) :=
    hi.congr hQ.symm Filter.EventuallyEq.rfl
  simpa only [MeasurableSpace.comap_id] using
    (@IndepFun_iff_Indep Ω W Ω mΩ mW mS f id _).mp hi'

end ProSto.Brownian
