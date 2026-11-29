import ProSto.Appendices.SourceTotalVariationCompleteness

/-!
# The source total-variation metric on original countable laws

The appendix says that total variation is a distance on the set of
probability measures and that this metric space is complete. This module
builds those structures on the original probability measures, using their
derived `ℓ¹` mass vectors and the source half-`ℓ¹` identity.
-/
open MeasureTheory Filter
open scoped lp
noncomputable section
namespace ProSto.Appendices

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- Original probability measures on the countable discrete measurable space. -/
def SourceProbabilityMeasure (E : Type*) [MeasurableSpace E] :=
  {μ : Measure E // IsProbabilityMeasure μ}

instance sourceProbabilityMeasureMetricSpace :
    MetricSpace (SourceProbabilityMeasure E) where
  dist μ ν := sourceTotalVariation μ.1 ν.1
  dist_self μ := by
    letI := μ.2
    have h := sourceMassL1_dist_eq_two_totalVariation μ.1 μ.1
    have hz : dist (sourceProbabilityMeasureToMassL1 μ.1)
        (sourceProbabilityMeasureToMassL1 μ.1) = 0 := dist_self _
    rw [h] at hz
    linarith
  eq_of_dist_eq_zero := by
    intro μ ν h
    letI := μ.2
    letI := ν.2
    have hmass := sourceMassL1_dist_eq_two_totalVariation μ.1 ν.1
    have hz : dist (sourceProbabilityMeasureToMassL1 μ.1)
        (sourceProbabilityMeasureToMassL1 ν.1) = 0 := by
      rw [hmass, h]
      ring
    have hv := dist_eq_zero.mp hz
    apply Subtype.ext
    calc
      μ.1 = countableProbabilityMeasure (sourceProbabilityMass μ.1) :=
        (sourceProbabilityMeasure_eq μ.1).symm
      _ = countableProbabilityMeasure (sourceProbabilityMass ν.1) := by
        apply congrArg countableProbabilityMeasure
        funext x
        have hfun := congrArg (fun f : ℓ¹(E, ℝ) => (f : E → ℝ)) hv
        exact congrFun hfun x
      _ = ν.1 := by exact sourceProbabilityMeasure_eq ν.1
  dist_comm μ ν := by
    letI := μ.2
    letI := ν.2
    have h₁ := sourceMassL1_dist_eq_two_totalVariation μ.1 ν.1
    have h₂ := sourceMassL1_dist_eq_two_totalVariation ν.1 μ.1
    have hd := dist_comm (sourceProbabilityMeasureToMassL1 μ.1)
      (sourceProbabilityMeasureToMassL1 ν.1)
    rw [h₁, h₂] at hd
    linarith
  dist_triangle μ ν ρ := by
    letI := μ.2
    letI := ν.2
    letI := ρ.2
    have h₁ := sourceMassL1_dist_eq_two_totalVariation μ.1 ρ.1
    have h₂ := sourceMassL1_dist_eq_two_totalVariation μ.1 ν.1
    have h₃ := sourceMassL1_dist_eq_two_totalVariation ν.1 ρ.1
    have ht := dist_triangle (sourceProbabilityMeasureToMassL1 μ.1)
      (sourceProbabilityMeasureToMassL1 ν.1)
      (sourceProbabilityMeasureToMassL1 ρ.1)
    rw [h₁, h₂, h₃] at ht
    linarith

instance sourceProbabilityMeasureCompleteSpace :
    CompleteSpace (SourceProbabilityMeasure E) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    have htv : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        sourceTotalVariation (u m).1 (u n).1 < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) ε hε
      refine ⟨N, ?_⟩
      intro m hm n hn
      exact hN m hm n hn
    obtain ⟨μ, hμ, hconv⟩ := sourceTotalVariation_complete
      (fun n => (u n).1) (fun n => (u n).2) htv
    let v : SourceProbabilityMeasure E := ⟨μ, hμ⟩
    refine ⟨v, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    refine ⟨N, ?_⟩
    intro n hn
    exact hN n hn

end ProSto.Appendices
