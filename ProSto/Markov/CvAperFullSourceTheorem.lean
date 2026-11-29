import ProSto.Markov.SourceKernelLawMeasures

/-! Full active source `cv-aper`, ch-markov.tex:2699ff through its printed
independent-product coupling proof. Original period one supplies product
irreducibility; original invariant probability supplies product recurrence;
actual meeting contributions cancel and survival tends to zero. All source
initial laws and original sample spaces are retained. -/
open MeasureTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- Original total-variation convergence for every initial probability, the
bounded-test law conclusion, and the literal convergence of all matrix rows. -/
theorem cv_aper_full_source_theorem
    (K : E → E → ℝ) (hK : ∀ x y, 0≤K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (haper : sourceKernelPeriod K z=1)
    (_hpositive : ∀ x, canonicalMeanReturnTime (realKernelENN K) (sourcePeriodENN_rows K hK hrow) x<⊤)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) :
    (∀ (ν : Measure E), IsProbabilityMeasure ν →
      Tendsto (fun n => ProSto.Appendices.sourceTotalVariation (sourceKernelLawMeasure (realKernelENN K) ν n) μ)
        atTop (𝓝 0)) ∧
    (∀ (ν : Measure E), IsProbabilityMeasure ν →
      ProSto.Appendices.SourceBoundedIntegralConvergence μ (sourceKernelLawMeasure (realKernelENN K) ν)) ∧
    (∀ x y, Tendsto (fun n => realKernelPower K n x y) atTop (𝓝 (μ {y}).toReal)) := by
  letI := hμ
  have hp := coupling_period_one_eventual_positive K hK hrow hirr z haper
  have ht (ν : Measure E) (hν : IsProbabilityMeasure ν) :=
    sourceKernelLawMeasure_tv_tendsto_of_eventualPositive (realKernelENN K) (sourcePeriodENN_rows K hK hrow)
      hp μ hμ hInv ν hν z
  have hb (ν : Measure E) (hν : IsProbabilityMeasure ν) :
      ProSto.Appendices.SourceBoundedIntegralConvergence μ (sourceKernelLawMeasure (realKernelENN K) ν) := by
    letI : ∀ n, IsProbabilityMeasure (sourceKernelLawMeasure (realKernelENN K) ν n) :=
      fun n => sourceKernelLawMeasure_probability _ (sourcePeriodENN_rows K hK hrow) ν hν n
    exact (ProSto.Appendices.sourceTotalVariation_convergence_three μ _).1.mpr
      ((ProSto.Appendices.sourceTotalVariation_convergence_three μ _).2.mpr (ht ν hν))
  refine ⟨ht,hb,?_⟩
  intro x y
  let ν : Measure E := Measure.dirac x
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : ∀ n, IsProbabilityMeasure (sourceKernelLawMeasure (realKernelENN K) ν n) :=
    fun n => sourceKernelLawMeasure_probability _ (sourcePeriodENN_rows K hK hrow) ν inferInstance n
  have hh := ((ProSto.Appendices.sourceTotalVariation_convergence_three μ
    (sourceKernelLawMeasure (realKernelENN K) ν)).2.mpr (ht ν inferInstance)) y
  have hs (n : ℕ) : sourceKernelLawMeasure (realKernelENN K) ν n {y}=countableKernelPower (realKernelENN K) n x y := by
    rw [sourceKernelLawMeasure_singleton]
    rw [tsum_eq_single x]
    · simp [ν]
    · intro w hw
      simp [ν,Pi.single_apply,hw,Ne.symm hw]
  have he (n : ℕ) : (countableKernelPower (realKernelENN K) n x y).toReal=realKernelPower K n x y := by
    rw [← ofReal_realKernelPower_eq_countableKernelPower K hK
      (realKernelPower_bounds_and_convolution_summable K hK hrow).2 n x y,
      ENNReal.toReal_ofReal ((realKernelPower_bounds_and_convolution_summable K hK hrow).1 n x y).1]
  simpa only [hs,he] using hh

/-- The original chain on arbitrary Ω converges in TV and against every
bounded test, for its actual original initial law, derived from its marginals. -/
theorem sourceMarkov_cv_aper_full_source_theorem
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y, 0≤K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (haper : sourceKernelPeriod K z=1)
    (hpositive : ∀ x, canonicalMeanReturnTime (realKernelENN K) (sourcePeriodENN_rows K hK hrow) x<⊤)
    (htransition : S.transition=realKernelENN K)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) :
    Tendsto (fun n => ProSto.Appendices.sourceTotalVariation
      (Measure.map (fun ω => S.trajectory ω n) S.measure) μ) atTop (𝓝 0) ∧
    ProSto.Appendices.SourceBoundedIntegralConvergence μ
      (fun n => Measure.map (fun ω => S.trajectory ω n) S.measure) := by
  letI := S.probability
  letI := hμ
  let ν := Measure.map (fun ω => S.trajectory ω 0) S.measure
  haveI : IsProbabilityMeasure ν := inferInstance
  have hh := cv_aper_full_source_theorem K hK hrow hirr z haper hpositive μ hμ hInv
  have he (n : ℕ) : Measure.map (fun ω => S.trajectory ω n) S.measure=sourceKernelLawMeasure (realKernelENN K) ν n := by
    rw [sourceMarkov_timeLaw_eq_initialAction,htransition]
  refine ⟨?_,?_⟩
  · simpa only [he] using hh.1 ν inferInstance
  · simpa only [he] using hh.2.1 ν inferInstance

variable [TopologicalSpace E] [DiscreteTopology E] [BorelSpace E]

/-- Literal weak convergence of the original probability laws in the source
discrete topology, obtained from the accepted source TV/weak equivalence. -/
theorem sourceMarkov_cv_aper_weak_full_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y, 0≤K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (haper : sourceKernelPeriod K z=1)
    (hpositive : ∀ x, canonicalMeanReturnTime (realKernelENN K) (sourcePeriodENN_rows K hK hrow) x<⊤)
    (htransition : S.transition=realKernelENN K)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) :
    letI := S.probability
    letI := hμ
    Tendsto (fun n => (Measure.map (fun ω => S.trajectory ω n) S.measure).toProbabilityMeasure)
      atTop (𝓝 μ.toProbabilityMeasure) := by
  letI := S.probability
  letI := hμ
  apply (ProSto.Appendices.sourceTotalVariation_convergence_weak μ _).mp
  exact (sourceMarkov_cv_aper_full_source_theorem S K hK hrow hirr z haper hpositive htransition μ hμ hInv).2

end ProSto.Markov
