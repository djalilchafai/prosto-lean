import ProSto.Brownian.HittingLawRemarksSurvivalTail
import ProSto.Brownian.HittingLawRemarksScaling

/-! Infinite mean for nonzero levels, derived from the actual survival law.
The zero level is handled by the separate actual Dirac-zero companion. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian

theorem levyGaussianInverseLaw_nonneg_ae (a : ℝ) :
    ∀ᵐ t ∂levyGaussianInverseLaw a, 0≤t := by
  unfold levyGaussianInverseLaw
  apply (ae_map_iff (show AEMeasurable (levyInverseSquare a) (gaussianReal 0 1) from by unfold levyInverseSquare;fun_prop)
    (show MeasurableSet {t : ℝ | 0≤t} from measurableSet_Ici)).mpr
  exact ae_of_all _ fun x => div_nonneg (sq_nonneg a) (sq_nonneg x)

theorem hittingLawSurvival_time_product_atTop (a : ℝ) (ha : a≠0) :
    Tendsto (fun t : ℝ => t*hittingLawSurvival a t) atTop atTop := by
  have hc : 0<2 * |a| * gaussianPDFReal 0 1 0 :=
    mul_pos (mul_pos (by norm_num) (abs_pos.mpr ha)) (gaussianPDFReal_pos 0 1 0 (by norm_num))
  have hh := (hittingLawSurvival_tail a ha).pos_mul_atTop hc Real.tendsto_sqrt_atTop
  apply Filter.Tendsto.congr' _ hh
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hs : Real.sqrt t ^ 2=t := Real.sq_sqrt ht.le
  calc
    hittingLawSurvival a t*Real.sqrt t*Real.sqrt t = hittingLawSurvival a t*(Real.sqrt t^2) := by ring
    _=t*hittingLawSurvival a t := by rw [hs];ring

theorem levyGaussianInverseLaw_not_integrable (a : ℝ) (ha : a≠0) :
    ¬Integrable (fun t : ℝ => t) (levyGaussianInverseLaw a) := by
  intro hi
  have hh := (hittingLawSurvival_time_product_atTop a ha).eventually_gt_atTop
    (∫ t : ℝ, t ∂levyGaussianInverseLaw a)
  obtain ⟨t,ht,htpos⟩ := (hh.and (eventually_gt_atTop (0:ℝ))).exists
  have hb := mul_meas_ge_le_integral_of_nonneg (levyGaussianInverseLaw_nonneg_ae a) hi t
  have hm : (levyGaussianInverseLaw a).real (Ioi t) ≤ (levyGaussianInverseLaw a).real (Ici t) :=
    measureReal_mono Ioi_subset_Ici_self (measure_ne_top _ _)
  have hh' := (mul_le_mul_of_nonneg_left hm htpos.le).trans hb
  exact (not_lt_of_ge hh') ht

theorem levyGaussianInverseLaw_mean_top (a : ℝ) (ha : a≠0) :
    (∫⁻ t : ℝ, ENNReal.ofReal t ∂levyGaussianInverseLaw a)=∞ := by
  by_contra hn
  have hi : Integrable (fun t : ℝ => t) (levyGaussianInverseLaw a) :=
    ⟨measurable_id.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (levyGaussianInverseLaw_nonneg_ae a)).mpr
        (lt_top_iff_ne_top.mpr hn)⟩
  exact levyGaussianInverseLaw_not_integrable a ha hi

theorem brownian_actual_hitting_mean_top {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hc : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a : ℝ) (ha : a≠0) :
    (∫⁻ ω, ENNReal.ofReal (brownianLevelHittingReal B a ω) ∂P)=∞ := by
  let : P.IsComplete := hc.ambient_isComplete
  have hmeas := brownian_level_hit_real_measurable P B hm hB.cont a
  rw [← lintegral_map (by fun_prop) hmeas,
    brownian_actual_hitting_inverse_chi_square P F hc B hB hm a]
  exact levyGaussianInverseLaw_mean_top a ha

end ProSto.Brownian
