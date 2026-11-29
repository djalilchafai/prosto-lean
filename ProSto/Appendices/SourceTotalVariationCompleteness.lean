import ProSto.Appendices.SourceCountableProbabilityMassGeometry
import ProSto.Appendices.SourceTotalVariationFormulas

/-!
# Completeness of countable probability laws in total variation

The source identifies total variation with one half of the `ℓ¹` distance and
then states that the space of countable probability laws is complete. This
module proves the resulting Cauchy-sequence conclusion for the original
probability measures, not only for their mass vectors.
-/
open MeasureTheory Filter
open scoped lp
noncomputable section
namespace ProSto.Appendices

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

theorem sourceMassL1_dist_eq_two_totalVariation
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    dist (sourceProbabilityMeasureToMassL1 μ)
      (sourceProbabilityMeasureToMassL1 ν) = 2 * sourceTotalVariation μ ν := by
  rw [dist_eq_norm]
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, one_div_one, Real.rpow_one, Real.norm_eq_abs]
  change (∑' x, |sourceProbabilityMass μ x - sourceProbabilityMass ν x|) =
    2 * sourceTotalVariation μ ν
  rw [sourceTotalVariation_halfL1]
  ring

/-- Every total-variation Cauchy sequence of probability measures on the
original countable discrete space converges in total variation to a
probability measure on that same space. -/
theorem sourceTotalVariation_complete
    (μn : ℕ → Measure E) (hμn : ∀ n, IsProbabilityMeasure (μn n))
    (hCauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      sourceTotalVariation (μn m) (μn n) < ε) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N, sourceTotalVariation (μn n) μ < ε := by
  letI (n : ℕ) : IsProbabilityMeasure (μn n) := hμn n
  letI := sourceCountableProbabilityMassSet_completeSpace E
  let u : ℕ → {f : ℓ¹(E, ℝ) // f ∈ sourceCountableProbabilityMassSet E} :=
    fun n => ⟨sourceProbabilityMeasureToMassL1 (μn n),
      sourceProbabilityMeasureToMassL1_mem (μn n)⟩
  have huCauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hCauchy (ε / 4) (by linarith)
    refine ⟨N, ?_⟩
    intro m hm n hn
    have htv := hN m hm n hn
    have hmass := sourceMassL1_dist_eq_two_totalVariation (μn m) (μn n)
    change dist (u m).1 (u n).1 < ε
    rw [hmass]
    linarith
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete huCauchy
  let μ := countableProbabilityMeasure (v.1 : ℓ¹(E, ℝ))
  have hμ : IsProbabilityMeasure μ :=
    sourceProbabilityMassSet_gives_probabilityMeasure v.1 v.2
  refine ⟨μ, hμ, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hv) ε hε
  refine ⟨N, ?_⟩
  intro n hn
  have hdist := hN n hn
  have hmass := sourceMassL1_dist_eq_two_totalVariation (μn n) μ
  have hμmass : sourceProbabilityMeasureToMassL1 μ = v.1 := by
    apply Subtype.ext
    funext x
    change sourceProbabilityMass μ x = (v.1 : ℓ¹(E, ℝ)) x
    change sourceProbabilityMass (countableProbabilityMeasure (v.1 : ℓ¹(E, ℝ))) x = _
    exact sourceProbabilityMassSet_measure_recovers_mass v.1 v.2 x
  have hdist' : dist (u n).1 v.1 < ε := by
    simpa only [Subtype.dist_eq] using hdist
  dsimp [u] at hdist'
  rw [← hμmass, hmass] at hdist'
  linarith

end ProSto.Appendices
