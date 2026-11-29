import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Bounded-test formulations of actual distributional convergence,
with original measures and maps retained explicitly. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace ProSto.Basics

theorem stableLevy_distribution_bounded_test_tendsto {Ω Ξ E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : ℕ → Measure Ω) (Q : Measure Ξ) [∀ n,IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → E) (Y : Ξ → E) (h : TendstoInDistribution X atTop Y P Q) (f : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω,f (X n ω) ∂P n) atTop (𝓝 (∫ ξ,f (Y ξ) ∂Q)) := by
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto f
  have he (n : ℕ) : (∫ x,f x ∂(P n).map (X n)) = ∫ ω,f (X n ω) ∂P n :=
    integral_map (h.forall_aemeasurable n) f.continuous.aestronglyMeasurable
  have he' : (∫ x,f x ∂Q.map Y) = ∫ ξ,f (Y ξ) ∂Q :=
    integral_map h.aemeasurable_limit f.continuous.aestronglyMeasurable
  change Tendsto (fun n => ∫ x,f x ∂(P n).map (X n)) atTop (𝓝 (∫ x,f x ∂Q.map Y)) at ht
  simpa only [he,he'] using ht

theorem stableLevy_distribution_of_bounded_test_tendsto {Ω Ξ E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : ℕ → Measure Ω) (Q : Measure Ξ) [∀ n,IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → E) (Y : Ξ → E) (hX : ∀ n,AEMeasurable (X n) (P n)) (hY : AEMeasurable Y Q)
    (h : ∀ f : E →ᵇ ℝ,Tendsto (fun n => ∫ ω,f (X n ω) ∂P n) atTop (𝓝 (∫ ξ,f (Y ξ) ∂Q))) :
    TendstoInDistribution X atTop Y P Q := by
  constructor
  · exact hX
  · exact hY
  · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have he (n : ℕ) : (∫ x,f x ∂(P n).map (X n)) = ∫ ω,f (X n ω) ∂P n :=
      integral_map (hX n) f.continuous.aestronglyMeasurable
    have he' : (∫ x,f x ∂Q.map Y) = ∫ ξ,f (Y ξ) ∂Q :=
      integral_map hY f.continuous.aestronglyMeasurable
    change Tendsto (fun n => ∫ x,f x ∂(P n).map (X n)) atTop (𝓝 (∫ x,f x ∂Q.map Y))
    simpa only [he,he'] using h f

end ProSto.Basics
