import ProSto.Gaussian.HeatC0ClassicalGraphClosure
import Mathlib.Analysis.Convex.Integral

/-! The closed classical graph is preserved by the actual Gaussian heat law.
This follows by integrating its actual translation invariance. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty
noncomputable section
namespace ProSto.Gaussian

theorem heatC0ClassicalGraph_evolve {n : ℕ} {f g : HeatC0Space n}
    (hp : (f,g) ∈ heatC0ClassicalCoreGraph n) (t : ℝ≥0) :
    (heatC0Operator n t f,heatC0Operator n t g) ∈ heatC0ClosedClassicalGraph n := by
  have hc : IsClosed (heatC0ClosedClassicalGraph n : Set (HeatC0Space n × HeatC0Space n)) := by
    rw [heatC0ClosedClassicalGraph_coe]
    exact isClosed_closure
  have hm (y : HeatGeneratorSpace n) :
      (heatC0Translate y f,heatC0Translate y g) ∈ heatC0ClosedClassicalGraph n := by
    change (heatC0Translate y f,heatC0Translate y g) ∈
      (heatC0ClosedClassicalGraph n : Set (HeatC0Space n × HeatC0Space n))
    rw [heatC0ClosedClassicalGraph_coe]
    exact subset_closure (heatC0ClassicalGraph_translate hp y)
  have hi := (heatC0ClosedClassicalGraph n).convex.integral_mem hc (.of_forall hm)
    ((heatC0Translate_integrable t f).prodMk (heatC0Translate_integrable t g))
  rw [integral_pair (heatC0Translate_integrable t f) (heatC0Translate_integrable t g)] at hi
  exact hi

theorem heatC0ClosedClassicalGraph_evolve {n : ℕ} {f g : HeatC0Space n}
    (hp : (f,g) ∈ heatC0ClosedClassicalGraph n) (t : ℝ≥0) :
    (heatC0Operator n t f,heatC0Operator n t g) ∈ heatC0ClosedClassicalGraph n := by
  have hc : IsClosed (heatC0ClosedClassicalGraph n : Set (HeatC0Space n × HeatC0Space n)) := by
    rw [heatC0ClosedClassicalGraph_coe]
    exact isClosed_closure
  have ht : Continuous (fun p : HeatC0Space n × HeatC0Space n =>
      (heatC0Operator n t p.1,heatC0Operator n t p.2)) :=
    ((heatC0Operator n t).continuous.comp continuous_fst).prodMk
      ((heatC0Operator n t).continuous.comp continuous_snd)
  have hs : closure (heatC0ClassicalCoreGraph n) ⊆
      {p | (heatC0Operator n t p.1,heatC0Operator n t p.2) ∈ heatC0ClosedClassicalGraph n} :=
    closure_minimal (fun p hp => heatC0ClassicalGraph_evolve hp t) (hc.preimage ht)
  have hp' : (f,g) ∈ closure (heatC0ClassicalCoreGraph n) := by
    change (f,g) ∈ (heatC0ClosedClassicalGraph n : Set (HeatC0Space n × HeatC0Space n)) at hp
    rwa [heatC0ClosedClassicalGraph_coe] at hp
  exact hs hp' 

theorem heatC0_integral_mem_closed_submodule {α B : Type*} [MeasurableSpace α]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (H : Submodule ℝ B) (hH : IsClosed (H : Set B)) {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → B} (hmem : ∀ᵐ x ∂μ, f x ∈ H) (hint : Integrable f μ) :
    (∫ x, f x ∂μ) ∈ H := by
  by_cases hμ : μ = 0
  · simpa only [hμ,integral_zero_measure] using H.zero_mem
  · haveI : NeZero μ := ⟨hμ⟩
    have ha := H.convex.average_mem hH hmem hint
    rw [← measure_smul_average]
    exact H.smul_mem _ ha

end ProSto.Gaussian
