import ProSto.Brownian.BrownianLevelHittingTime
import ProSto.Brownian.ScalingComplete

/-! The literal pathwise infimum/rescaling equalities in the hitting-law
remarks. Empty hitting sets retain infinity, with a strictly positive
finite time factor. Brownian scaling is derived from the primitive process. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian

theorem brownianLevelHittingTime_space_div {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (a : ℝ) (ha : a≠0) (ω : Ω) :
    brownianLevelHittingTime B a ω=brownianLevelHittingTime (fun t ω => B t ω/a) 1 ω := by
  rw [brownianLevelHittingTime_eq_iInf,brownianLevelHittingTime_eq_iInf]
  change (⨅ t : ℝ≥0, ⨅ (_ : B t ω=a), (t:ℝ≥0∞))=
    ⨅ t : ℝ≥0, ⨅ (_ : B t ω/a=1), (t:ℝ≥0∞)
  simp_rw [div_eq_one_iff_eq ha]

theorem brownianLevelHittingTime_time_mul {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (a : ℝ) (c : ℝ≥0) (hc : c≠0) (ω : Ω) :
    brownianLevelHittingTime B a ω=(c:ℝ≥0∞)*brownianLevelHittingTime (fun t ω => B (c*t) ω) a ω := by
  have hcE : (c:ℝ≥0∞)≠0 := by exact_mod_cast hc
  simp_rw [brownianLevelHittingTime_eq_iInf,ENNReal.mul_iInf_of_ne hcE ENNReal.coe_ne_top]
  apply le_antisymm
  · apply le_iInf
    intro t
    apply le_iInf
    intro h
    exact iInf_le_of_le (c*t) (iInf_le_of_le h (by simp))
  · apply le_iInf
    intro s
    apply le_iInf
    intro h
    have he : c*(s/c)=s := by field_simp
    have hb : B (c*(s/c)) ω=a := by rw [he];exact h
    apply iInf_le_of_le (s/c)
    apply iInf_le_of_le hb
    simp [← ENNReal.coe_mul,he]

theorem brownianLevelHittingTime_printed_scaling {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (a : ℝ) (ha : 0<a) (ω : Ω) :
    brownianLevelHittingTime B a ω=
      (Real.toNNReal (a^2):ℝ≥0∞)*brownianLevelHittingTime
        (fun t ω => B (Real.toNNReal (a^2)*t) ω/a) 1 ω := by
  rw [brownianLevelHittingTime_space_div B a ha.ne' ω]
  exact brownianLevelHittingTime_time_mul _ 1 _ (Real.toNNReal_pos.mpr (sq_pos_of_pos ha)).ne' ω

theorem brownian_hitting_printed_rescaling_isBrownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (a : ℝ) (ha : 0<a) :
    IsBrownianReal (fun t ω => B (Real.toNNReal (a^2)*t) ω/a) P := by
  have hh := space_time_scaled_brownian hB (Real.toNNReal (a^2))
    (Real.toNNReal_pos.mpr (sq_pos_of_pos ha)).ne'
  have hs : Real.sqrt (Real.toNNReal (a^2):ℝ)=a := by
    rw [Real.coe_toNNReal _ (sq_nonneg a),Real.sqrt_sq_eq_abs,abs_of_pos ha]
  simpa only [hs,div_eq_mul_inv,mul_comm] using hh

end ProSto.Brownian
