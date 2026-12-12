import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.EssSup

/-! Positive extended Lp moment/essential-supremum norms for an actual
measure, including the endpoint product estimates needed for general-r
conditional Holder. Infinity and zero products are retained throughout. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def sourcePositiveMeasureLpNorm {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (U : E → ℝ≥0∞) (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p=∞ then essSup U μ else (∫⁻ z, (U z)^p.toReal ∂μ)^(1/p.toReal)

 theorem sourcePositiveMeasureLpNorm_top_mul
    {E : Type*} [MeasurableSpace E] (μ : Measure E) (U V : E → ℝ≥0∞)
    (hU : Measurable U) (hV : Measurable V) (q : ℝ≥0∞) (hq : 1 ≤ q) :
    sourcePositiveMeasureLpNorm μ (fun z => U z*V z) q ≤
      essSup U μ*sourcePositiveMeasureLpNorm μ V q := by
  by_cases hqt : q=∞
  · have hh := ENNReal.essSup_mul_le (μ:=μ) U V
    change essSup (fun z => U z*V z) μ ≤ _ at hh
    simpa [sourcePositiveMeasureLpNorm,hqt] using hh
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqt
    have hb : (∫⁻ z, (U z*V z)^q.toReal ∂μ) ≤
        (essSup U μ)^q.toReal*(∫⁻ z, (V z)^q.toReal ∂μ) := by
      calc
        _ ≤ ∫⁻ z, (essSup U μ)^q.toReal*(V z)^q.toReal ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [ae_le_essSup (f:=U) (μ:=μ)] with z hz
          rw [ENNReal.mul_rpow_of_nonneg _ _ hqr.le]
          exact mul_le_mul (ENNReal.rpow_le_rpow hz hqr.le) le_rfl bot_le bot_le
        _ = _ := lintegral_const_mul _ (hV.pow_const q.toReal)
    have hh := ENNReal.rpow_le_rpow hb (by positivity : 0 ≤ 1/q.toReal)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/q.toReal)] at hh
    simpa only [sourcePositiveMeasureLpNorm,ite_eq_right hqt,one_div,ENNReal.rpow_rpow_inv hqr.ne'] using hh

 theorem sourcePositiveMeasureLpNorm_mul_top
    {E : Type*} [MeasurableSpace E] (μ : Measure E) (U V : E → ℝ≥0∞)
    (hU : Measurable U) (hV : Measurable V) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    sourcePositiveMeasureLpNorm μ (fun z => U z*V z) p ≤
      sourcePositiveMeasureLpNorm μ U p*essSup V μ := by
  have hh := sourcePositiveMeasureLpNorm_top_mul μ V U hV hU p hp
  have he : (fun z => V z*U z)=(fun z => U z*V z) := funext fun z => mul_comm _ _
  rw [he] at hh
  exact hh.trans_eq (mul_comm _ _)

end ProSto.Conditioning
