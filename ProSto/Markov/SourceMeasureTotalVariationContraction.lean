import ProSto.Markov.KernelLawMeasureCompositionContraction
import ProSto.Markov.SourceSignedTestTotalVariation
import ProSto.Markov.SourceInvariantMeasureEquilibrium

/-! Contraction for the original probability measures on a countable space, with
the printed intermediate bounded-test inequality. -/
open MeasureTheory ProSto.Appendices
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem source_measure_tv_contraction_steps (K : E → E → ℝ) (hk : ∀ x y, 0≤K x y)
    (hr : ∀ x, ∑' y,K x y=1) (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    let A := sourceKernelLawMeasure (realKernelENN K)
    sourceTotalVariation (A μ 1) (A ν 1) ≤ sourceTotalVariation μ ν ∧
    (chapterInvariantMeasure (realKernelENN K) μ → ∀ n,
      sourceTotalVariation (A ν (n+1)) μ ≤ sourceTotalVariation (A ν n) μ) ∧
    ∀ f : E → ℝ, (∀ x, |f x|≤1) →
      let Pf := sourceCountableKernelAverage K f
      (∀ x, |Pf x|≤1) ∧
      |(∫ x, Pf x ∂μ)-(∫ x, Pf x ∂ν)| ≤ sSup (sourceBoundedTestValues μ ν) ∧
      sSup (sourceBoundedTestValues μ ν)=2*sourceTotalVariation μ ν := by
  intro A
  have row (x : E) : HasSum (K x) 1 := by
    by_cases h : Summable (K x)
    · simpa only [hr x] using h.hasSum
    · exact (one_ne_zero ((hr x).symm.trans (tsum_eq_zero_of_not_summable h))).elim
  have prob (η : Measure E) [IsProbabilityMeasure η] (n : ℕ) : IsProbabilityMeasure (A η n) :=
    sourceKernelLawMeasure_probability _ (sourcePeriodENN_rows K hk hr) η inferInstance n
  have mass (η : Measure E) [IsProbabilityMeasure η] : sourceProbabilityMass (A η 1) =
      sourceKernelLawAction K (sourceProbabilityMass η) := by
    ext y
    change (sourceKernelLawMeasure _ η 1 {y}).toReal=_
    simp only [sourceKernelLawMeasure_singleton,countableKernelPower_one]
    change (∑' x,η {x}*ENNReal.ofReal (K x y)).toReal=_
    rw [ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top (measure_ne_top η _) ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro x
    simp only [sourceProbabilityMass,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hk x y)]
  have contract (η ξ : Measure E) [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
      sourceTotalVariation (A η 1) (A ξ 1) ≤ sourceTotalVariation η ξ := by
    letI := prob η 1
    letI := prob ξ 1
    rw [sourceTotalVariation_eq_mass,sourceTotalVariation_eq_mass,mass,mass]
    exact source_markov_totalVariation_contraction K hk row _ _
      (sourceProbabilityMass_hasSum η) (sourceProbabilityMass_hasSum ξ)
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
  refine ⟨contract μ ν,?_,?_⟩
  · intro inv n
    letI := prob ν n
    have h := contract (A ν n) μ
    change sourceTotalVariation (sourceKernelLawMeasure _ (sourceKernelLawMeasure _ ν n) 1)
      (sourceKernelLawMeasure _ μ 1) ≤ _ at h
    rwa [sourceKernelLawMeasure_compose,sourceKernelLawMeasure_invariant _ _ inv.2.2] at h
  · intro f hf Pf
    have hPf := sourceCountableKernelAverage_bounded K hk row f hf
    have bound : BddAbove (sourceBoundedTestValues μ ν) := by
      rw [sourceBoundedTestValues_eq]
      refine ⟨∑' x, |sourceProbabilityMass μ x-sourceProbabilityMass ν x|,?_⟩
      rintro _ ⟨g,rfl⟩
      exact source_countablePairing_difference_bound _ _ g.val (sourceProbabilityMass_hasSum μ)
        (sourceProbabilityMass_hasSum ν) g.property
    refine ⟨hPf,le_csSup bound ⟨⟨Pf,hPf⟩,rfl⟩,?_⟩
    rw [(sourceTotalVariation_duality μ ν).1]
    ring

end ProSto.Markov
