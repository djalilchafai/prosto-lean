import ProSto.Basics.StableLevyDistributionBoundedTests
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! A convergent deterministic real coordinate can be paired with
varying-space distributional convergence in a separable metric space.
This uses the actual weak continuity of products, without requiring an
additive group structure on the trajectory space. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace ProSto.Basics

def stableLevyDiracProbability (c : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac c,inferInstance⟩

theorem stableLevy_dirac_probability_tendsto (c : ℕ → ℝ) (d : ℝ) (hc : Tendsto c atTop (𝓝 d)) :
    Tendsto (fun n => stableLevyDiracProbability (c n)) atTop (𝓝 (stableLevyDiracProbability d)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  change Tendsto (fun n => ∫ x,f x ∂Measure.dirac (c n)) atTop (𝓝 (∫ x,f x ∂Measure.dirac d))
  simp only [integral_dirac]
  exact f.continuous.continuousAt.tendsto.comp hc

theorem stableLevy_distribution_pair_deterministic {Ω Ξ E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (P : ℕ → Measure Ω) (Q : Measure Ξ) [∀ n,IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → E) (Y : Ξ → E) (h : TendstoInDistribution X atTop Y P Q)
    (c : ℕ → ℝ) (d : ℝ) (hc : Tendsto c atTop (𝓝 d)) :
    TendstoInDistribution (fun n ω => (X n ω,c n)) atTop (fun ξ => (Y ξ,d)) P Q := by
  constructor
  · intro n
    exact (h.forall_aemeasurable n).prodMk aemeasurable_const
  · exact h.aemeasurable_limit.prodMk aemeasurable_const
  · have ht := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (h.tendsto.prodMk_nhds (stableLevy_dirac_probability_tendsto c d hc))
    have he (n : ℕ) :
        ProbabilityMeasure.prod (((P n).map (X n)).toProbabilityMeasure : ProbabilityMeasure E) (stableLevyDiracProbability (c n)) =
        ((P n).map (fun ω => (X n ω,c n))).toProbabilityMeasure := by
      apply Subtype.ext
      change ((P n).map (X n)).prod (Measure.dirac (c n)) = _
      rw [Measure.prod_dirac]
      exact AEMeasurable.map_map_of_aemeasurable (by fun_prop) (h.forall_aemeasurable n)
    have he' : ProbabilityMeasure.prod ((Q.map Y).toProbabilityMeasure : ProbabilityMeasure E) (stableLevyDiracProbability d) =
        (Q.map (fun ξ => (Y ξ,d))).toProbabilityMeasure := by
      apply Subtype.ext
      change (Q.map Y).prod (Measure.dirac d) = _
      rw [Measure.prod_dirac]
      exact AEMeasurable.map_map_of_aemeasurable (by fun_prop) h.aemeasurable_limit
    change Tendsto (fun n => ProbabilityMeasure.prod
      (((P n).map (X n)).toProbabilityMeasure : ProbabilityMeasure E) (stableLevyDiracProbability (c n))) atTop
      (𝓝 (ProbabilityMeasure.prod ((Q.map Y).toProbabilityMeasure : ProbabilityMeasure E) (stableLevyDiracProbability d))) at ht
    simpa only [he,he'] using ht

end ProSto.Basics
