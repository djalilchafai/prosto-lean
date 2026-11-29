import ProSto.Basics.StableLevyCenteredCompoundCountableMaximum
import ProSto.Basics.StableLevyRightContinuousCompactSupremum

/-! The actual compact-time L2 maximum estimate for bounded-band compound
paths. Right continuity identifies the full supremum with countably many
measurable observations; no raw filtration completeness is used. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyCenteredCompoundPath_isCadlag (μ : Measure ℝ) (rate : ℝ) (ω : StableLevyCompoundPathSample) :
    IsCadlag (stableLevyCenteredCompoundPath μ rate ω) := by
  exact (stableLevyCompoundPath_isCadlag ω).continuous_comp₂
    (show Continuous (fun t : ℝ≥0 => rate*(t : ℝ)*(∫ x : ℝ,x ∂μ)) by fun_prop).isCadlag continuous_sub

def stableLevyCenteredCompoundCompactMaximum (μ : Measure ℝ) (rate : ℝ)
    (T : ℝ≥0) (ω : StableLevyCompoundPathSample) : ℝ≥0∞ :=
  ⨆ t : Iic T,ENNReal.ofReal ((stableLevyCenteredCompoundPath μ rate ω t.val)^2)

theorem stableLevyCenteredCompoundCompactMaximum_countable (μ : Measure ℝ) (rate : ℝ) (T : ℝ≥0) :
    stableLevyCenteredCompoundCompactMaximum μ rate T =
      stableLevyCenteredCompoundCountableMaximum μ rate (stableLevyCompactDenseTime T) := by
  funext ω
  exact stableLevy_right_continuous_compact_supremum _ (stableLevyCenteredCompoundPath_isCadlag μ rate ω).isRightContinuous T

theorem stableLevyCenteredCompoundCompactMaximum_measurable (μ : Measure ℝ) (rate : ℝ) (T : ℝ≥0) :
    Measurable (stableLevyCenteredCompoundCompactMaximum μ rate T) := by
  rw [stableLevyCenteredCompoundCompactMaximum_countable]
  exact stableLevyCenteredCompoundCountableMaximum_measurable μ rate _

theorem stableLevyCenteredCompound_compact_maximum_lintegral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (b : ℝ≥0) (hb : ∀ᵐ x : ℝ ∂μ, |x| ≤ (b : ℝ)) (T : ℝ≥0) :
    (∫⁻ ω,stableLevyCenteredCompoundCompactMaximum μ rate T ω ∂stableLevyCompoundPathInput μ rate) ≤
      ENNReal.ofReal (4*rate*(T : ℝ)*(∫ x : ℝ,x^2 ∂μ)) := by
  rw [stableLevyCenteredCompoundCompactMaximum_countable]
  exact stableLevyCenteredCompound_countable_maximum_lintegral μ rate hr b hb T _ (fun i => min_le_left _ _)


theorem stableLevyCenteredCompoundCompactMaximum_zero (μ : Measure ℝ) (rate : ℝ) (ω : StableLevyCompoundPathSample) :
    stableLevyCenteredCompoundCompactMaximum μ rate 0 ω = 0 := by
  apply le_antisymm (iSup_le (fun t => ?_)) bot_le
  have ht : t.val = 0 := le_antisymm t.property bot_le
  rw [ht,stableLevyCenteredCompoundPath_zero]
  simp

end ProSto.Basics
