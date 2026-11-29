import ProSto.Markov.PeriodicClassLawTransport

/-! Apply the accepted aperiodic coupling theorem to the derived restricted
kernel, then include its laws in the original state space. -/
open MeasureTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem periodicClassLimitMeasure_probability (C : Set E) (μ : Measure E)
    (hμ : IsProbabilityMeasure μ) (hC : 0<μ C) :
    IsProbabilityMeasure (periodicClassLimitMeasure C μ) := by
  haveI := periodicNormalizedClassMeasure_probability C μ hμ hC
  rw [← periodicNormalizedClassMeasure_lift C μ]
  infer_instance

theorem periodicClassLaw_totalVariation_tendsto (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (i : Fin (sourceKernelPeriod K z))
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x}))
    (ν : Measure E) (hν : IsProbabilityMeasure ν) (hs : ν (sourcePeriodClass K hirr z i)ᶜ=0) :
    Tendsto (fun n => ProSto.Appendices.sourceTotalVariation
      (sourceKernelLawMeasure (realKernelENN K) ν (n*sourceKernelPeriod K z))
      (periodicClassLimitMeasure (sourcePeriodClass K hirr z i) μ)) atTop (𝓝 0) := by
  let C := sourcePeriodClass K hirr z i
  let L := periodicClassRealKernel K hirr z i
  let μi := periodicNormalizedClassMeasure C μ
  let νi := periodicSubtypeMeasure C ν
  have hμi : IsProbabilityMeasure μi := periodicNormalizedClassMeasure_probability C μ hμ
    (periodicClass_positive_mass K hK hrow hirr z i μ hμ hInv)
  have hνi : IsProbabilityMeasure νi := periodicSubtypeMeasure_probability C ν hν hs
  obtain ⟨x,hx⟩ := sourcePeriodClass_nonempty K hK hrow hirr z i
  have ht := (cv_aper_full_source_theorem L
    (periodicClassRealKernel_nonneg K hK hrow hirr z i)
    (periodicClassRealKernel_rows K hK hrow hirr z i)
    (periodicClassRealKernel_irreducible K hK hrow hirr z i) ⟨x,hx⟩
    (periodicClassRealKernel_period_one K hK hrow hirr z i ⟨x,hx⟩)
    (periodicClassSkeleton_positiveRecurrent K hK hrow hirr z i μ hμ hInv)
    μi hμi (periodicClassSkeleton_invariant K hK hrow hirr z i μ hInv)).1 νi hνi
  have hnonneg (n : ℕ) : 0≤ProSto.Appendices.sourceTotalVariation
      (sourceKernelLawMeasure (realKernelENN K) ν (n*sourceKernelPeriod K z))
      (periodicClassLimitMeasure C μ) := by
    haveI : IsProbabilityMeasure (sourceKernelLawMeasure (realKernelENN K) ν (n*sourceKernelPeriod K z)) :=
      sourceKernelLawMeasure_probability _ (sourcePeriodENN_rows K hK hrow) ν hν _
    haveI : IsProbabilityMeasure μi := hμi
    haveI : IsProbabilityMeasure (periodicClassLimitMeasure C μ) := by
      rw [← periodicNormalizedClassMeasure_lift C μ]
      infer_instance
    rw [ProSto.Appendices.sourceTotalVariation_attained]
    exact abs_nonneg _
  apply squeeze_zero hnonneg _ ht
  intro n
  haveI : IsProbabilityMeasure μi := hμi
  haveI : IsProbabilityMeasure (sourceKernelLawMeasure (periodicClassSkeleton K hirr z i) νi n) :=
    sourceKernelLawMeasure_probability _ (periodicClassSkeleton_rows K hK hrow hirr z i) νi hνi n
  have hh := periodicLift_totalVariation_le C
    (sourceKernelLawMeasure (periodicClassSkeleton K hirr z i) νi n) μi
  rw [periodicClassLaw_lift_sampled K hK hrow hirr z i ν hs n,
    periodicNormalizedClassMeasure_lift C μ] at hh
  exact hh

end ProSto.Markov
