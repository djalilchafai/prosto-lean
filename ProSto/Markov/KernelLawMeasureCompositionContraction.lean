import ProSto.Markov.FiniteSourceRowProbabilityPowers
import ProSto.Markov.TotalVariationSourceContraction

/-! Actual measure-valued kernel composition and the source Markov
contraction lemma, transported from the accepted mass-vector formulation. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem sourceKernelLawMeasure_compose (K : E → E → ℝ≥0∞) (ν : Measure E) (n m : ℕ) :
    sourceKernelLawMeasure K (sourceKernelLawMeasure K ν n) m=sourceKernelLawMeasure K ν (n+m) := by
  apply Measure.ext_of_singleton
  intro y
  simp only [sourceKernelLawMeasure_singleton]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp_rw [mul_assoc,ENNReal.tsum_mul_left]
  simp_rw [← countableKernelPower_add]

theorem sourceKernelLawMeasure_power_sampled (K : E → E → ℝ≥0∞) (ν : Measure E) (r n : ℕ) :
    sourceKernelLawMeasure (countableKernelPower K r) ν n=sourceKernelLawMeasure K ν (r*n) := by
  apply Measure.ext_of_singleton
  intro y
  simp only [sourceKernelLawMeasure_singleton,sourcePeriod_countable_power_mul]

variable [Fintype E]

theorem finiteSourceKernelLawMeasure_probabilityMass (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (ν : Measure E) (hν : IsProbabilityMeasure ν) (n : ℕ) :
    ProSto.Appendices.sourceProbabilityMass (sourceKernelLawMeasure (realKernelENN K) ν n)=
      sourceKernelLawAction (realKernelPower K n) (ProSto.Appendices.sourceProbabilityMass ν) := by
  ext y
  have hh := finiteSourceRowPower_eq_law_atom K hK hrow ν hν n y
  simpa only [ProSto.Appendices.sourceProbabilityMass,finiteSourceRowPower,sourceKernelLawAction,tsum_fintype] using hh.symm

theorem finiteSourceKernelLawMeasure_TV_contraction (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (ν μ : Measure E) (hν : IsProbabilityMeasure ν) (hμ : IsProbabilityMeasure μ) (n : ℕ) :
    ProSto.Appendices.sourceTotalVariation (sourceKernelLawMeasure (realKernelENN K) ν n)
      (sourceKernelLawMeasure (realKernelENN K) μ n)≤ProSto.Appendices.sourceTotalVariation ν μ := by
  letI := hν
  letI := hμ
  haveI := sourceKernelLawMeasure_probability (realKernelENN K) (sourcePeriodENN_rows K hK hrow) ν hν n
  haveI := sourceKernelLawMeasure_probability (realKernelENN K) (sourcePeriodENN_rows K hK hrow) μ hμ n
  rw [ProSto.Appendices.sourceTotalVariation_eq_mass,ProSto.Appendices.sourceTotalVariation_eq_mass,
    finiteSourceKernelLawMeasure_probabilityMass K hK hrow ν hν n,
    finiteSourceKernelLawMeasure_probabilityMass K hK hrow μ hμ n]
  have hr : ∀ x,HasSum (K x) 1 := by
    intro x
    have hh : (∑ y,K x y)=1 := by simpa only [tsum_fintype] using hrow x
    rw [← hh]
    exact hasSum_fintype _
  have hp := source_realKernelPower_probability K hK hr n
  exact source_markov_totalVariation_contraction (realKernelPower K n) (fun x y => (hp x).2 y)
    (fun x => (hp x).1) _ _ (ProSto.Appendices.sourceProbabilityMass_hasSum ν)
    (ProSto.Appendices.sourceProbabilityMass_hasSum μ) (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)

end ProSto.Markov
