import ProSto.Basics.StableLevyBandJumpEnergy
import ProSto.Basics.StableLevyCenteredCompoundCompactMaximum
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Actual uniform compact-time small-band control from the primitive
asymmetric Levy measure. The cutoff-energy bound vanishes at zero without
any second moment hypothesis on the original heavy-tailed increments. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyBand_compact_maximum_lintegral_le (α p ε R : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (hεR : ε < R) (T : ℝ≥0) :
    (∫⁻ ω,stableLevyCenteredCompoundCompactMaximum (stableLevyBandJumpLaw α p ε R)
      (stableLevyBandJumpRate α p ε R) T ω
      ∂stableLevyCompoundPathInput (stableLevyBandJumpLaw α p ε R) (stableLevyBandJumpRate α p ε R)) ≤
      ENNReal.ofReal (4*(T : ℝ)*((α/(2-α))*R^(2-α))) := by
  haveI := stableLevyBandJumpLaw_probability α p ε R hα hp0 hp1 hε hεR
  have hr : 0 < stableLevyBandJumpRate α p ε R := stableLevyBandJumpMeasure_mass_positive α p ε R hα hp0 hp1 hε hεR
  have hR : 0 ≤ R := (hε.trans hεR).le
  have hh := stableLevyCenteredCompound_compact_maximum_lintegral (stableLevyBandJumpLaw α p ε R)
    (stableLevyBandJumpRate α p ε R) hr ⟨R,hR⟩ (stableLevyBandJumpLaw_bound α p ε R) T
  apply hh.trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = 4*(T : ℝ)*(stableLevyBandJumpRate α p ε R*(∫ x : ℝ,x^2 ∂stableLevyBandJumpLaw α p ε R)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (stableLevyBandJumpLaw_energy_le α p ε R hα hα2 hp0 hp1 hε hεR) (by positivity)

theorem stableLevyBand_compact_probability_bound (α p ε R : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (hεR : ε < R)
    (T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    stableLevyCompoundPathInput (stableLevyBandJumpLaw α p ε R) (stableLevyBandJumpRate α p ε R)
      {ω | ∃ t : ℝ≥0,t ≤ T ∧ δ < |stableLevyCenteredCompoundPath (stableLevyBandJumpLaw α p ε R)
        (stableLevyBandJumpRate α p ε R) ω t|} ≤
      ENNReal.ofReal (4*(T : ℝ)*((α/(2-α))*R^(2-α)))/ENNReal.ofReal (δ^2) := by
  let μ := stableLevyBandJumpLaw α p ε R
  let r := stableLevyBandJumpRate α p ε R
  let Q := stableLevyCompoundPathInput μ r
  have hsub : {ω | ∃ t : ℝ≥0,t ≤ T ∧ δ < |stableLevyCenteredCompoundPath μ r ω t|} ⊆
      {ω | ENNReal.ofReal (δ^2) ≤ stableLevyCenteredCompoundCompactMaximum μ r T ω} := by
    rintro ω ⟨t,ht,hcross⟩
    have hs : δ^2 ≤ (stableLevyCenteredCompoundPath μ r ω t)^2 := by
      have hh := mul_nonneg (sub_nonneg.mpr hcross.le) (add_nonneg (abs_nonneg (stableLevyCenteredCompoundPath μ r ω t)) hδ.le)
      nlinarith [sq_abs (stableLevyCenteredCompoundPath μ r ω t)]
    exact (ENNReal.ofReal_le_ofReal hs).trans (le_iSup (fun s : Iic T => ENNReal.ofReal ((stableLevyCenteredCompoundPath μ r ω s.val)^2)) ⟨t,ht⟩)
  apply (measure_mono hsub).trans
  apply (meas_ge_le_lintegral_div
    (stableLevyCenteredCompoundCompactMaximum_measurable μ r T).aemeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hδ))) ENNReal.ofReal_ne_top).trans
  have hh := stableLevyBand_compact_maximum_lintegral_le α p ε R hα hα2 hp0 hp1 hε hεR T
  exact mul_le_mul_of_nonneg_right hh bot_le

theorem stableLevyBand_energy_tendsto_zero (α : ℝ) (hα2 : α < 2) (T : ℝ≥0) :
    Tendsto (fun R : ℝ => ENNReal.ofReal (4*(T : ℝ)*((α/(2-α))*R^(2-α)))) (𝓝 0) (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => R^(2-α)) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (sub_pos.mpr hα2).ne'] using
      (Real.continuous_rpow_const (sub_pos.mpr hα2).le).tendsto 0
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((ht.const_mul (α/(2-α))).const_mul (4*(T : ℝ)))
  simpa only [Function.comp_def,Real.zero_rpow (sub_pos.mpr hα2).ne',MulZeroClass.mul_zero,ENNReal.ofReal_zero] using hh

end ProSto.Basics
