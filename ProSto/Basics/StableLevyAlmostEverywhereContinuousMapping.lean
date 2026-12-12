import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! A proved almost-everywhere continuous mapping theorem for the
finite-prefix trajectory maps. Continuity on the full parameter space
is unnecessary; null boundary arrivals can be removed under the limit
law. This generic lemma supplies no process or convergence contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_probability_map_tendsto_of_ae_continuousAt
    {E F : Type*} [MetricSpace E] [MetricSpace F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    (μs : ℕ → ProbabilityMeasure E) (μ : ProbabilityMeasure E)
    (hμ : Tendsto μs atTop (𝓝 μ)) (f : E → F) (hf : Measurable f)
    (hc : ∀ᵐ x ∂(μ : Measure E),ContinuousAt f x) :
    Tendsto (fun n => (μs n).map f) atTop (𝓝 (μ.map f)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro C hC
  have hmap (n : ℕ) : ((μs n).map f : Measure F) C = (μs n : Measure E) (f ⁻¹' C) := by
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hf hC.measurableSet]
  have hmaplim : (μ.map f : Measure F) C = (μ : Measure E) (f ⁻¹' C) := by
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hf hC.measurableSet]
  simp_rw [hmap,hmaplim]
  have hae : closure (f ⁻¹' C) ≤ᵐ[(μ : Measure E)] f ⁻¹' C := by
    filter_upwards [hc] with x hx hcl
    have hmem := mem_closure_image hx hcl
    exact (closure_minimal (image_preimage_subset f C) hC) hmem
  calc
    _ ≤ limsup (fun n => (μs n : Measure E) (closure (f ⁻¹' C))) atTop :=
      limsup_le_limsup (Eventually.of_forall (fun n => measure_mono subset_closure))
    _ ≤ (μ : Measure E) (closure (f ⁻¹' C)) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ isClosed_closure
    _ ≤ (μ : Measure E) (f ⁻¹' C) := measure_mono_ae hae

theorem stableLevy_tendstoInDistribution_ae_continuous_comp
    {Ω Ξ E F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MetricSpace E] [MetricSpace F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    (P : ℕ → Measure Ω) (Q : Measure Ξ) [∀ n,IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → E) (Y : Ξ → E)
    (h : TendstoInDistribution X atTop Y P Q) (f : E → F) (hf : Measurable f)
    (hc : ∀ᵐ ξ ∂Q,ContinuousAt f (Y ξ)) :
    TendstoInDistribution (fun n => f ∘ X n) atTop (f ∘ Y) P Q := by
  constructor
  · intro n
    exact hf.comp_aemeasurable (h.forall_aemeasurable n)
  · exact hf.comp_aemeasurable h.aemeasurable_limit
  · have hcae : ∀ᵐ x ∂Q.map Y,ContinuousAt f x := by
      exact (ae_map_iff h.aemeasurable_limit (by
        exact (IsGδ.setOfPred_continuousAt f).measurableSet)).mpr hc
    have ht := stableLevy_probability_map_tendsto_of_ae_continuousAt
      (fun n => ((P n).map (X n)).toProbabilityMeasure) (Q.map Y).toProbabilityMeasure h.tendsto f hf hcae
    have he (n : ℕ) :
        ProbabilityMeasure.map (((P n).map (X n)).toProbabilityMeasure : ProbabilityMeasure E) f =
        ((P n).map (f ∘ X n)).toProbabilityMeasure := by
      apply Subtype.ext
      exact AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (h.forall_aemeasurable n)
    have he' : ProbabilityMeasure.map ((Q.map Y).toProbabilityMeasure : ProbabilityMeasure E) f =
        (Q.map (f ∘ Y)).toProbabilityMeasure := by
      apply Subtype.ext
      exact AEMeasurable.map_map_of_aemeasurable hf.aemeasurable h.aemeasurable_limit
    simpa only [he,he'] using ht

end ProSto.Basics
