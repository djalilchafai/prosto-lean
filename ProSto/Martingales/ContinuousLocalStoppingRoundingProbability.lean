import ProSto.Martingales.ContinuousLocalCeilingStoppingTime
import Mathlib.MeasureTheory.Integral.Indicator

/-! Strict raw stopping gaps yield arbitrarily small actual probabilities of
upward-grid overshoot. Resolution is selected from primitive measurable data;
no error-probability or approximation contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_stoppingGridStep (j : ℕ) : ℝ≥0 := 1/(2 : ℝ≥0)^j

 theorem continuousLocal_stoppingGridStep_pos (j : ℕ) : 0<continuousLocal_stoppingGridStep j := by
  unfold continuousLocal_stoppingGridStep
  positivity

 theorem continuousLocal_stoppingGridStep_tendsto :
    Tendsto continuousLocal_stoppingGridStep atTop (𝓝 0) := by
  apply NNReal.tendsto_coe.mp
  change Tendsto (fun j : ℕ => ((1/(2 : ℝ≥0)^j : ℝ≥0) : ℝ)) atTop (𝓝 (0 : ℝ))
  simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_pow,NNReal.coe_ofNat,one_div_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1 : ℝ)/2<1)

 theorem continuousLocal_rounding_gap_eventually {Ω : Type*}
    (α τ : Ω → ℝ≥0∞) (δ : ℕ → ℝ≥0) (hδ : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ ω, α ω < τ ω) (ω : Ω) : ∀ᶠ j in atTop, ¬ τ ω ≤ α ω+(δ j : ℝ≥0∞) := by
  have hco : Tendsto (fun j => (δ j : ℝ≥0∞)) atTop (𝓝 0) := by
    convert ((ENNReal.continuous_coe : Continuous ((↑) : ℝ≥0 → ℝ≥0∞)).tendsto 0).comp hδ using 1 <;> rfl
  have hh : Tendsto (fun j => α ω+(δ j : ℝ≥0∞)) atTop (𝓝 (α ω)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => α ω) atTop (𝓝 (α ω))).add hco
  exact (hh.eventually (Iio_mem_nhds (hgap ω))).mono (fun _ h => not_le_of_gt h)

 theorem continuousLocal_rounding_error_measure_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (α τ : Ω → ℝ≥0∞)
    (hα : Measurable α) (hτ : Measurable τ) (hgap : ∀ ω, α ω < τ ω) :
    Tendsto (fun j => P {ω | τ ω ≤ α ω+(continuousLocal_stoppingGridStep j : ℝ≥0∞)})
      atTop (𝓝 0) := by
  have hE (j : ℕ) : MeasurableSet {ω | τ ω ≤ α ω+(continuousLocal_stoppingGridStep j : ℝ≥0∞)} :=
    measurableSet_le hτ (hα.add measurable_const)
  have hlim : ∀ᵐ ω ∂P, ∀ᶠ j in atTop,
      (ω ∈ {ω | τ ω ≤ α ω+(continuousLocal_stoppingGridStep j : ℝ≥0∞)}) ↔ ω ∈ (∅ : Set Ω) := by
    apply Eventually.of_forall
    intro ω
    filter_upwards [continuousLocal_rounding_gap_eventually α τ _ continuousLocal_stoppingGridStep_tendsto hgap ω]
      with j hj
    simpa only [mem_ofPred_eq,mem_empty_iff_false,iff_false] using hj
  simpa only [measure_empty] using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    (μ := P) atTop MeasurableSet.empty hE hlim

 theorem continuousLocal_rounding_resolution_exists {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (α τ : Ω → ℝ≥0∞)
    (hα : Measurable α) (hτ : Measurable τ) (hgap : ∀ ω, α ω < τ ω)
    (ε : ℝ) (hε : 0<ε) (N : ℕ) :
    ∃ j ≥ N, P {ω | τ ω ≤ α ω+(continuousLocal_stoppingGridStep j : ℝ≥0∞)} ≤ ENNReal.ofReal ε := by
  have hh := (continuousLocal_rounding_error_measure_tendsto P α τ hα hτ hgap).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨j,hj,hjN⟩ := (hh.and (eventually_ge_atTop N)).exists
  exact ⟨j,hjN,hj.le⟩

end
end ProSto.Martingales
