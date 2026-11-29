import ProSto.Martingales.ContinuousLocalStoppingRoundingProbability
import Mathlib.Probability.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Normed

/-! Countably valued upward rounding of a strict raw announcing sequence.
The resolution and the almost-sure eventually-early property are derived
from actual measurable stopping times and finite measure. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_roundedAnnouncingSequence_exists {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (F : Filtration ℝ≥0 mΩ)
    (α : ℕ → Ω → ℝ≥0∞) (τ : Ω → ℝ≥0∞)
    (hα : ∀ k, IsStoppingTime F (α k)) (hτ : IsStoppingTime F τ)
    (hgap : ∀ k ω, α k ω < τ ω)
    (hlim : ∀ ω, Tendsto (fun k => α k ω) atTop (𝓝 (τ ω))) :
    ∃ s : ℕ → Ω → ℝ≥0∞,
      (∀ k, IsStoppingTime F (s k)) ∧ (∀ k, (range (s k)).Countable) ∧
      (∀ ω, Tendsto (fun k => s k ω) atTop (𝓝 (τ ω))) ∧
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop, s k ω < τ ω := by
  classical
  have hex (k : ℕ) := continuousLocal_rounding_resolution_exists P (α k) τ
    (hα k).measurable' hτ.measurable' (hgap k) ((1/2 : ℝ)^k) (by positivity) k
  choose r hrk hrP using hex
  let δ : ℕ → ℝ≥0 := fun k => continuousLocal_stoppingGridStep (r k)
  have hdpos (k) : 0<δ k := continuousLocal_stoppingGridStep_pos _
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono hrk tendsto_id
  have hd : Tendsto δ atTop (𝓝 0) := continuousLocal_stoppingGridStep_tendsto.comp hr
  let s : ℕ → Ω → ℝ≥0∞ := fun k => continuousLocal_ceilingTime (δ k) (α k)
  have hs (k) : IsStoppingTime F (s k) :=
    continuousLocal_ceilingTime_isStoppingTime F (δ k) (hdpos k) (α k) (hα k)
  have hc (k) : (range (s k)).Countable := continuousLocal_ceilingTime_countable_range _ _
  have hdc : Tendsto (fun k => (δ k : ℝ≥0∞)) atTop (𝓝 0) := by
    convert (ENNReal.continuous_coe.tendsto 0).comp hd using 1 <;> rfl
  have hslim (ω) : Tendsto (fun k => s k ω) atTop (𝓝 (τ ω)) := by
    have hu : Tendsto (fun k => α k ω+(δ k : ℝ≥0∞)) atTop (𝓝 (τ ω)) := by
      simpa only [add_zero] using (hlim ω).add hdc
    exact (hlim ω).squeeze hu
      (fun k => continuousLocal_ceilingTime_lower (δ k) (hdpos k) (α k) ω)
      (fun k => continuousLocal_ceilingTime_upper (δ k) (hdpos k) (α k) ω)
  have hb (k) : P {ω | τ ω ≤ s k ω} ≤ ENNReal.ofReal ((1/2 : ℝ)^k) := by
    apply le_trans (measure_mono ?_) (hrP k)
    intro ω hω
    exact hω.trans (continuousLocal_ceilingTime_upper (δ k) (hdpos k) (α k) ω)
  have hq : Summable (fun k : ℕ => (1/2 : ℝ)^k) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hsum : (∑' k, P {ω | τ ω ≤ s k ω}) ≠ ⊤ :=
    ne_top_of_le_ne_top hq.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hb)
  refine ⟨s,hs,hc,hslim,?_⟩
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  exact hω.mono (fun k hk => lt_of_not_ge hk)

end
end ProSto.Martingales
