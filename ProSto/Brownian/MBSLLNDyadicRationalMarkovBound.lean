import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import ProSto.Brownian.MBSLLNDyadicGridMCTAssembly

/-!
# Markov bound for the measurable rational-time Brownian supremum

Source: `ch-brownien.tex:880–887`. The preceding MCT assembly bounds the
ENNReal supremum of the squared ratio over rational times in a dyadic block.
This file applies Markov's inequality directly to that measurable
ENNReal-valued representative. The identification with the pathwise block
supremum on continuous paths is supplied by
`MBSLLNDyadicGridSupIdentification.lean` and
`MBSLLNDyadicSupPathControl.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ProSto.Brownian

theorem dyadicRationalBlockSup_measure_lt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    P {ω | ENNReal.ofReal (ε ^ 2) <
      dyadicRationalBlockSupMeasurable hB n ω} ≤
      ENNReal.ofReal (8 / ε ^ 2) * (2 : ℝ≥0∞)⁻¹ ^ n := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  let S := dyadicRationalBlockSupMeasurable hB n
  have hSmeas : AEMeasurable S P :=
    (measurable_dyadicRationalBlockSupMeasurable hB n).aemeasurable
  have hThresholdNeZero : ENNReal.ofReal (ε ^ 2) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hε2
  have hThresholdNeTop : ENNReal.ofReal (ε ^ 2) ≠ ∞ :=
    ENNReal.ofReal_ne_top
  have hSubset : {ω | ENNReal.ofReal (ε ^ 2) < S ω} ⊆
      {ω | ENNReal.ofReal (ε ^ 2) ≤ S ω} := by
    intro ω hω
    change ENNReal.ofReal (ε ^ 2) < S ω at hω
    exact hω.le
  have hSupInt : ∫⁻ ω, S ω ∂P =
      ∫⁻ ω, dyadicRationalBlockSup B n ω ∂P := by
    apply lintegral_congr_ae
    exact dyadicRationalBlockSupMeasurable_ae_eq hB n
  calc
    P {ω | ENNReal.ofReal (ε ^ 2) < S ω} ≤
        P {ω | ENNReal.ofReal (ε ^ 2) ≤ S ω} := measure_mono hSubset
    _ ≤ (∫⁻ ω, S ω ∂P) / ENNReal.ofReal (ε ^ 2) :=
      meas_ge_le_lintegral_div hSmeas hThresholdNeZero hThresholdNeTop
    _ = (∫⁻ ω, dyadicRationalBlockSup B n ω ∂P) /
        ENNReal.ofReal (ε ^ 2) := by rw [hSupInt]
    _ ≤ ENNReal.ofReal (8 / (2 : ℝ) ^ n) /
        ENNReal.ofReal (ε ^ 2) := by
      exact ENNReal.div_le_div_right
        (dyadicRationalBlockSup_lintegral_bound hB n)
        (ENNReal.ofReal (ε ^ 2))
    _ = ENNReal.ofReal (8 / ε ^ 2) * (2 : ℝ≥0∞)⁻¹ ^ n := by
      rw [← ENNReal.ofReal_div_of_pos hε2]
      have hpow : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [hpow, ← ENNReal.ofReal_pow (by positivity : 0 ≤ (1 / 2 : ℝ))]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [one_div_pow]
      field_simp

end ProSto.Brownian
