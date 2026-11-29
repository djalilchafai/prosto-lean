import ProSto.Markov.PeriodicClassConvergence

/-! Full active source `cvloiper`, ch-markov.tex:2817–2838. The original
periodic classes and normalized original invariant law are retained. The
printed proof applies `cv-aper` to the derived actual restriction of P^d.
All initial laws supported in the class, all rows (also outside-class target
states), and the original process on arbitrary Ω are included. -/
open MeasureTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- Literal TV convergence, bounded-test law convergence, and every original
matrix row on each original periodic class. -/
theorem cvloiper_full_source_theorem
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E)
    (_hpositive : ∀ x,canonicalMeanReturnTime (realKernelENN K) (sourcePeriodENN_rows K hK hrow) x<⊤)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x}))
    (i : Fin (sourceKernelPeriod K z)) :
    (∀ ν : Measure E,IsProbabilityMeasure ν → ν (sourcePeriodClass K hirr z i)ᶜ=0 →
      Tendsto (fun n => ProSto.Appendices.sourceTotalVariation
        (sourceKernelLawMeasure (realKernelENN K) ν (n*sourceKernelPeriod K z))
        (periodicClassLimitMeasure (sourcePeriodClass K hirr z i) μ)) atTop (𝓝 0)) ∧
    (∀ ν : Measure E,IsProbabilityMeasure ν → ν (sourcePeriodClass K hirr z i)ᶜ=0 →
      ProSto.Appendices.SourceBoundedIntegralConvergence
        (periodicClassLimitMeasure (sourcePeriodClass K hirr z i) μ)
        (fun n => sourceKernelLawMeasure (realKernelENN K) ν (n*sourceKernelPeriod K z))) ∧
    (∀ x∈sourcePeriodClass K hirr z i,∀ y,
      Tendsto (fun n => realKernelPower K (n*sourceKernelPeriod K z) x y) atTop
        (𝓝 ((periodicClassLimitMeasure (sourcePeriodClass K hirr z i) μ) {y}).toReal)) := by
  let C := sourcePeriodClass K hirr z i
  let μi := periodicClassLimitMeasure C μ
  haveI : IsProbabilityMeasure μi := periodicClassLimitMeasure_probability C μ hμ
    (periodicClass_positive_mass K hK hrow hirr z i μ hμ hInv)
  have ht := periodicClassLaw_totalVariation_tendsto K hK hrow hirr z i μ hμ hInv
  have hb (ν : Measure E) (hν : IsProbabilityMeasure ν) (hs : ν Cᶜ=0) :
      ProSto.Appendices.SourceBoundedIntegralConvergence μi
        (fun n => sourceKernelLawMeasure (realKernelENN K) ν (n*sourceKernelPeriod K z)) := by
    letI : ∀ n,IsProbabilityMeasure (sourceKernelLawMeasure (realKernelENN K) ν (n*sourceKernelPeriod K z)) :=
      fun n => sourceKernelLawMeasure_probability _ (sourcePeriodENN_rows K hK hrow) ν hν _
    exact (ProSto.Appendices.sourceTotalVariation_convergence_three μi _).1.mpr
      ((ProSto.Appendices.sourceTotalVariation_convergence_three μi _).2.mpr (ht ν hν hs))
  refine ⟨ht,hb,?_⟩
  intro x hx y
  let ν : Measure E := Measure.dirac x
  have hν : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hs : ν Cᶜ=0 := by simp [ν,hx,C]
  letI : ∀ n,IsProbabilityMeasure (sourceKernelLawMeasure (realKernelENN K) ν (n*sourceKernelPeriod K z)) :=
    fun n => sourceKernelLawMeasure_probability _ (sourcePeriodENN_rows K hK hrow) ν hν _
  have hh := ((ProSto.Appendices.sourceTotalVariation_convergence_three μi _).2.mpr (ht ν hν hs)) y
  have he (n : ℕ) : sourceKernelLawMeasure (realKernelENN K) ν (n*sourceKernelPeriod K z) {y}=
      ENNReal.ofReal (realKernelPower K (n*sourceKernelPeriod K z) x y) := by
    rw [sourceKernelLawMeasure_singleton,tsum_eq_single x]
    · simp only [ν,Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton x),Pi.one_apply,one_mul]
      exact (ofReal_realKernelPower_eq_countableKernelPower K hK
        (realKernelPower_bounds_and_convolution_summable K hK hrow).2 _ _ _).symm
    · intro w hw
      simp [ν,hw,Ne.symm hw]
  simpa only [he,ENNReal.toReal_ofReal ((realKernelPower_bounds_and_convolution_summable K hK hrow).1 _ _ _).1] using hh

/-- Original primitive Markov chain on arbitrary Ω, with its actual initial
law supported on the original periodic class. -/
theorem sourceMarkov_cvloiper_full_source_theorem
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E)
    (hpositive : ∀ x,canonicalMeanReturnTime (realKernelENN K) (sourcePeriodENN_rows K hK hrow) x<⊤)
    (htransition : S.transition=realKernelENN K)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x}))
    (i : Fin (sourceKernelPeriod K z))
    (hs : Measure.map (fun ω => S.trajectory ω 0) S.measure (sourcePeriodClass K hirr z i)ᶜ=0) :
    Tendsto (fun n => ProSto.Appendices.sourceTotalVariation
      (Measure.map (fun ω => S.trajectory ω (n*sourceKernelPeriod K z)) S.measure)
      (periodicClassLimitMeasure (sourcePeriodClass K hirr z i) μ)) atTop (𝓝 0) ∧
    ProSto.Appendices.SourceBoundedIntegralConvergence
      (periodicClassLimitMeasure (sourcePeriodClass K hirr z i) μ)
      (fun n => Measure.map (fun ω => S.trajectory ω (n*sourceKernelPeriod K z)) S.measure) := by
  letI := S.probability
  let ν := Measure.map (fun ω => S.trajectory ω 0) S.measure
  have hh := cvloiper_full_source_theorem K hK hrow hirr z hpositive μ hμ hInv i
  have he (n : ℕ) : Measure.map (fun ω => S.trajectory ω (n*sourceKernelPeriod K z)) S.measure=
      sourceKernelLawMeasure (realKernelENN K) ν (n*sourceKernelPeriod K z) := by
    rw [sourceMarkov_timeLaw_eq_initialAction,htransition]
  exact ⟨by simpa only [he] using hh.1 ν inferInstance hs,
    by simpa only [he] using hh.2.1 ν inferInstance hs⟩

variable [TopologicalSpace E] [DiscreteTopology E] [BorelSpace E]

/-- The literal convergence in law of X_(nd), on the original sample space. -/
theorem sourceMarkov_cvloiper_weak_full_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (hirr : RealKernelIrreducible K) (z : E)
    (hpositive : ∀ x,canonicalMeanReturnTime (realKernelENN K) (sourcePeriodENN_rows K hK hrow) x<⊤)
    (htransition : S.transition=realKernelENN K)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x}))
    (i : Fin (sourceKernelPeriod K z))
    (hs : Measure.map (fun ω => S.trajectory ω 0) S.measure (sourcePeriodClass K hirr z i)ᶜ=0) :
    letI := S.probability
    letI := periodicClassLimitMeasure_probability (sourcePeriodClass K hirr z i) μ hμ
      (periodicClass_positive_mass K hK hrow hirr z i μ hμ hInv)
    Tendsto (fun n => (Measure.map (fun ω => S.trajectory ω (n*sourceKernelPeriod K z)) S.measure).toProbabilityMeasure)
      atTop (𝓝 (periodicClassLimitMeasure (sourcePeriodClass K hirr z i) μ).toProbabilityMeasure) := by
  letI := S.probability
  letI := periodicClassLimitMeasure_probability (sourcePeriodClass K hirr z i) μ hμ
    (periodicClass_positive_mass K hK hrow hirr z i μ hμ hInv)
  exact (ProSto.Appendices.sourceTotalVariation_convergence_weak _ _).mp
    (sourceMarkov_cvloiper_full_source_theorem S K hK hrow hirr z hpositive htransition μ hμ hInv i hs).2

end ProSto.Markov
