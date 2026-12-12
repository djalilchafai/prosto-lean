import ProSto.Conditioning.SourceConditionalGeneralHolderIntegralNorm

/-! Full positive extended general-r Holder for actual measure moments and
essential suprema. The only exponent hypothesis is the original inverse-sum
identity on exponents in[1,infinity]; no finite-moment input is required. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourcePositiveMeasureLpNorm_holder
    {E : Type*} [MeasurableSpace E] (μ : Measure E) (U V : E → ℝ≥0∞)
    (hU : Measurable U) (hV : Measurable V)
    (p q r : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (heq : 1/r=1/p+1/q) :
    sourcePositiveMeasureLpNorm μ (fun z => U z*V z) r ≤
      sourcePositiveMeasureLpNorm μ U p*sourcePositiveMeasureLpNorm μ V q := by
  by_cases hpt : p=∞
  · have hh : r⁻¹=q⁻¹ := by simpa [hpt,one_div] using heq
    have hrt : r=q := by simpa using congrArg (fun x : ℝ≥0∞ => x⁻¹) hh
    subst r
    simpa [sourcePositiveMeasureLpNorm,hpt] using sourcePositiveMeasureLpNorm_top_mul μ U V hU hV q hq
  by_cases hqt : q=∞
  · have hh : r⁻¹=p⁻¹ := by simpa [hqt,one_div] using heq
    have hrt : r=p := by simpa using congrArg (fun x : ℝ≥0∞ => x⁻¹) hh
    subst r
    simpa [sourcePositiveMeasureLpNorm,hqt] using sourcePositiveMeasureLpNorm_mul_top μ U V hU hV p hp
  have hp0 : p≠0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q≠0 := (zero_lt_one.trans_le hq).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hreal : 1/r.toReal=1/p.toReal+1/q.toReal := by
    have hh := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add (by simpa [one_div] using hp0) (by simpa [one_div] using hq0)] at hh
    simpa using hh
  have hrr : 0 < r.toReal := one_div_pos.mp (by rw [hreal]; positivity)
  have hrt : r≠∞ := (ENNReal.toReal_pos_iff.mp hrr).2.ne
  have hrp : r.toReal < p.toReal := lt_of_one_div_lt_one_div hpr
    (by rw [hreal]; exact lt_add_of_pos_right _ (one_div_pos.mpr hqr))
  have hT : Real.HolderTriple p.toReal q.toReal r.toReal :=
    ⟨by simpa only [one_div] using hreal.symm, hpr, hqr⟩
  have hh := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hT μ hU.aemeasurable hV.aemeasurable
  change (∫⁻ z, (U z*V z)^r.toReal ∂μ)^(1/r.toReal) ≤ _ at hh
  simpa only [sourcePositiveMeasureLpNorm,ite_eq_right hrt,ite_eq_right hpt,ite_eq_right hqt] using hh

end ProSto.Conditioning
