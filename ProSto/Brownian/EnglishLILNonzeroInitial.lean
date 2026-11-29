import ProSto.Brownian.LLIArbitraryInitialValue
import ProSto.Brownian.EnglishTimeInversionInitialBoundary
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! English D26. The small-time LIL needs a centered numerator. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem english_lil_small_scale_tendsto_positive_zero :
    Tendsto lliSmallTimeScale (𝓝[>] (0:ℝ≥0)) (𝓝[>] (0:ℝ)) := by
  let l := 𝓝[>] (0:ℝ≥0)
  have ht : Tendsto (fun t : ℝ≥0 => (t:ℝ)) l (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlog := Real.continuous_mul_log.continuousAt.tendsto.comp ht
  have hr : Tendsto (fun t : ℝ≥0 => -(2*((t:ℝ)*Real.log t))) l (𝓝 0) := by
    simpa using (hlog.const_mul 2).neg
  have hsmall : ∀ᶠ t : ℝ≥0 in l, (t:ℝ) < Real.exp (-1) := ht.eventually_lt_const (Real.exp_pos _)
  have hpos : ∀ᶠ t : ℝ≥0 in l, 0 < t := self_mem_nhdsWithin
  have harg : ∀ᶠ t : ℝ≥0 in l, 0 < Real.log (Real.log (1/(t:ℝ))) := by
    filter_upwards [hsmall,hpos] with t hs hp
    have hl := Real.log_lt_log (show (0:ℝ)<t from hp) hs
    rw [Real.log_exp] at hl
    apply Real.log_pos
    rw [one_div,Real.log_inv]
    linarith
  have hprod : Tendsto (fun t : ℝ≥0 => 2*(t:ℝ)*Real.log (Real.log (1/(t:ℝ)))) l (𝓝 0) := by
    apply squeeze_zero' _ _ hr
    · filter_upwards [harg] with t h using mul_nonneg (by positivity) h.le
    · filter_upwards [hpos,hsmall] with t hp hs
      have ht1 : (t:ℝ) < 1 := hs.trans (Real.exp_lt_one_iff.mpr (by norm_num))
      have hl : 0 < Real.log (1/(t:ℝ)) := Real.log_pos ((one_lt_div (show (0:ℝ) < t from hp)).mpr ht1)
      have hle := Real.log_le_sub_one_of_pos hl
      rw [one_div,Real.log_inv] at hle ⊢
      nlinarith [mul_le_mul_of_nonneg_left hle (show (0:ℝ) ≤ 2*(t:ℝ) by positivity)]
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · change Tendsto (fun t : ℝ≥0 => Real.sqrt (2*(t:ℝ)*Real.log (Real.log (1/(t:ℝ))))) l (𝓝 0)
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp hprod)
  · filter_upwards [harg,hpos] with t h hp
    exact Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (show (0:ℝ)<t from hp)) h)

theorem english_lil_raw_diverges_of_positive_initial (b : ℝ≥0 → ℝ) (hb : ContinuousAt b 0) (h0 : 0 < b 0) :
    Tendsto (fun t => b t / lliSmallTimeScale t) (𝓝[>] 0) atTop := by
  have h := english_lil_small_scale_tendsto_positive_zero.inv_tendsto_nhdsGT_zero.atTop_mul_pos h0
    (hb.tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [div_eq_mul_inv,Pi.inv_apply,mul_comm] using h

theorem english_lil_nonzero_initial_counterexample :
    let P := brownianSourceVectorProbability 1
    let B := englishDeterministicNonzeroStart
    IsEnglishSourceBrownian 1 P B ∧ ∀ᵐ ω ∂P,
      liminf (fun t => ((B t ω 0/lliSmallTimeScale t : ℝ) : EReal)) (𝓝[>] 0) = ⊤ ∧
      limsup (fun t => ((B t ω 0/lliSmallTimeScale t : ℝ) : EReal)) (𝓝[>] 0) = ⊤ := by
  refine ⟨englishDeterministicNonzeroStart_isEnglish,?_⟩
  filter_upwards [englishDeterministicNonzeroStart_isEnglish.continuous_ae,
    englishDeterministicNonzeroStart_initial] with ω hc h0
  have hp : 0 < englishDeterministicNonzeroStart 0 ω 0 := by rw [h0]; exact zero_lt_one
  have h := EReal.tendsto_coe_atTop.comp (english_lil_raw_diverges_of_positive_initial _
    ((continuous_apply 0).comp hc).continuousAt hp)
  exact ⟨h.liminf_eq,h.limsup_eq⟩

end ProSto.Brownian
