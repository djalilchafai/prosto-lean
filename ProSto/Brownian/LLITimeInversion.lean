import ProSto.Brownian.LLISmallTimeStandard
import ProSto.Brownian.TimeInversionComplete

/-! The large-time LIL follows from the small-time result by the source's
invariance under time inversion. No completion assumption is imposed. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology Pointwise
noncomputable section
namespace ProSto.Brownian

def lliLargeTimeScale (t : ℝ≥0) : ℝ :=
  Real.sqrt (2*(t:ℝ)*Real.log (Real.log (t:ℝ)))

theorem lli_scale_time_inversion (s : ℝ≥0) (hs : 0<s) :
    lliSmallTimeScale s = (s:ℝ)*lliLargeTimeScale s⁻¹ := by
  have hsR : 0<(s:ℝ) := hs
  unfold lliSmallTimeScale lliLargeTimeScale
  simp only [NNReal.coe_inv, one_div]
  have he : 2*(s:ℝ)*Real.log (Real.log ((s:ℝ)⁻¹)) =
      (s:ℝ)^2*(2*(s:ℝ)⁻¹*Real.log (Real.log ((s:ℝ)⁻¹))) := by
    field_simp
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hsR.le]

theorem lli_ratio_time_inversion {Ω : Type*} (B : ℝ≥0→Ω→ℝ)
    (s : ℝ≥0) (hs : 0<s) (ω : Ω) :
    timeInvertedPath B s ω /lliSmallTimeScale s =
      B s⁻¹ ω /lliLargeTimeScale s⁻¹ := by
  rw [lli_scale_time_inversion s hs]
  exact mul_div_mul_left _ _ (ne_of_gt (show 0<(s:ℝ) from hs))

theorem lli_large_time_standard {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0→Ω→ℝ)
    (hB : IsBrownianReal B P) (hm : ∀t,Measurable (B t)) :
    ∀ᵐ ω ∂P,
      liminf (fun t : ℝ≥0 => ((B t ω/lliLargeTimeScale t:ℝ):EReal)) atTop = -1 ∧
      limsup (fun t : ℝ≥0 => ((B t ω/lliLargeTimeScale t:ℝ):EReal)) atTop = 1 := by
  have hmI : ∀t,Measurable (timeInvertedPath B t) :=
    fun t => (hm t⁻¹).const_mul (t:ℝ)
  filter_upwards [lli_small_time_standard P (timeInvertedPath B)
    (timeInverted_isBrownianReal hB) hmI] with ω hω
  have he : (fun s : ℝ≥0 => ((timeInvertedPath B s ω/lliSmallTimeScale s:ℝ):EReal))
      =ᶠ[𝓝[>] (0:ℝ≥0)]
      (fun s : ℝ≥0 => ((B s⁻¹ ω/lliLargeTimeScale s⁻¹:ℝ):EReal)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [lli_ratio_time_inversion B s hs ω]
  have hi : map (fun s : ℝ≥0 => s⁻¹) (𝓝[>] (0:ℝ≥0)) = atTop := inv_nhdsGT_zero
  rw [Filter.liminf_congr he,Filter.limsup_congr he] at hω
  change liminf ((fun t : ℝ≥0 => ((B t ω/lliLargeTimeScale t:ℝ):EReal)) ∘ Inv.inv)
      (𝓝[>] (0:ℝ≥0)) = -1 ∧
    limsup ((fun t : ℝ≥0 => ((B t ω/lliLargeTimeScale t:ℝ):EReal)) ∘ Inv.inv)
      (𝓝[>] (0:ℝ≥0)) = 1 at hω
  simpa only [Filter.liminf_comp,Filter.limsup_comp,hi] using hω
end ProSto.Brownian
