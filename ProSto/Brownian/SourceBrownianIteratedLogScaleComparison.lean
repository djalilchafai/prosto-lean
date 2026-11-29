import ProSto.Brownian.BrownianStrongLawArbitraryInitial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The quantitative comparison of the three long-time scales in the
source's observation following the law of the iterated logarithm. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

/-- The LIL denominator grows strictly faster than √t and strictly slower
than t, as quantified by the two scale ratios tending to zero. -/
theorem brownian_lil_between_sqrt_and_linear :
    Tendsto (fun t : ℝ≥0 => Real.sqrt (t:ℝ)/lliLargeTimeScale t) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ≥0 => lliLargeTimeScale t/(t:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hlog := Real.tendsto_log_atTop.comp ht
  have hlarge := Real.tendsto_log_atTop.comp hlog
  have hfactor : Tendsto (fun t : ℝ≥0 => Real.sqrt (2*Real.log (Real.log (t:ℝ)))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hlarge.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have hdiv : Tendsto (fun t : ℝ≥0 => Real.log (t:ℝ)/(t:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have half : Tendsto (fun t : ℝ≥0 => Real.log (Real.log (t:ℝ))/(t:ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
    · filter_upwards [hlog.eventually_ge_atTop 1] with t h
      exact div_nonneg (Real.log_nonneg h) t.property
    · filter_upwards [hlog.eventually_ge_atTop 0] with t h
      exact div_le_div_of_nonneg_right (Real.log_le_self h) t.property
  constructor
  · apply (hfactor.const_div_atTop (1:ℝ)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with t ht
    have hpos : 0 < Real.sqrt (t:ℝ) := Real.sqrt_pos.mpr ht
    unfold lliLargeTimeScale
    rw [show 2*(t:ℝ)*Real.log (Real.log (t:ℝ)) = (t:ℝ)*(2*Real.log (Real.log (t:ℝ))) by ring,
      Real.sqrt_mul (x := (t:ℝ)) t.property _]
    rw [← div_div,div_self hpos.ne']
  · have hsqrt : Tendsto (fun t : ℝ≥0 => Real.sqrt (2*(Real.log (Real.log (t:ℝ))/(t:ℝ)))) atTop (𝓝 0) := by
      simpa only [mul_zero,Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto _).comp (half.const_mul (2:ℝ))
    apply hsqrt.congr'
    filter_upwards [ht.eventually_gt_atTop 0] with t h
    have eq : 2*(Real.log (Real.log (t:ℝ))/(t:ℝ)) =
        (2*(t:ℝ)*Real.log (Real.log (t:ℝ)))/(t:ℝ)^2 := by field_simp
    rw [eq,Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq (x := (t:ℝ)) t.property]
    rfl

/-- The one-time Gaussian normalization, the almost-sure strong law and both
nonzero LIL endpoints are evaluated on the same original Brownian process. -/
theorem brownian_source_long_time_three_scales {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    Tendsto (fun t : ℝ≥0 => Real.sqrt (t:ℝ)/lliLargeTimeScale t) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ≥0 => lliLargeTimeScale t/(t:ℝ)) atTop (𝓝 0) ∧
    (∀ t : ℝ≥0, 0<t → HasLaw (fun ω => Real.sqrt (t:ℝ)*((B t ω-B 0 ω)/(t:ℝ))) (gaussianReal 0 1) P) ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => B t ω/(t:ℝ)) atTop (𝓝 0) ∧
      liminf (fun t : ℝ≥0 => ((B t ω/lliLargeTimeScale t:ℝ):EReal)) atTop = -1 ∧
      limsup (fun t : ℝ≥0 => ((B t ω/lliLargeTimeScale t:ℝ):EReal)) atTop = 1) := by
  refine ⟨brownian_lil_between_sqrt_and_linear.1,brownian_lil_between_sqrt_and_linear.2,
    fun t ht => brownian_normalized_mean_hasLaw P _ (lli_center_isBrownian hi hl hc) t ht,?_⟩
  filter_upwards [brownian_arbitraryInitial_ratio_ae P B hi hl hc,lli_full_source P B hm hi hl hc] with ω hstrong hlil
  exact ⟨hstrong,hlil.2.2⟩

end ProSto.Brownian
