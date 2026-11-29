import ProSto.Brownian.LLISmallTimeLowerBound

/-! The exact two small-time LIL limits for a standard scalar Brownian
process. Arbitrary initial values and time inversion are subsequent stages. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem lli_small_time_standard {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P,
      Filter.liminf (fun t : ℝ≥0 => ((B t ω/lliSmallTimeScale t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ≥0)) = -1 ∧
      Filter.limsup (fun t : ℝ≥0 => ((B t ω/lliSmallTimeScale t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ≥0)) = 1 := by
  have hup := lli_small_time_limsup_le_one P B hB hm
  have hlo := lli_small_time_limsup_ge_one P B hB hm
  have hnup := lli_small_time_limsup_le_one P (fun t ω => -B t ω) hB.neg (fun t => (hm t).neg)
  have hnlo := lli_small_time_limsup_ge_one P (fun t ω => -B t ω) hB.neg (fun t => (hm t).neg)
  filter_upwards [hup,hlo,hnup,hnlo] with ω hu hl hnu hnl
  have hneg : Filter.limsup (fun t : ℝ≥0 => (((-B t ω)/lliSmallTimeScale t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ≥0)) = 1 := le_antisymm hnu hnl
  have he : (fun t : ℝ≥0 => (((-B t ω)/lliSmallTimeScale t : ℝ) : EReal)) =
      -(fun t : ℝ≥0 => ((B t ω/lliSmallTimeScale t : ℝ) : EReal)) := by
    funext t
    simp only [Pi.neg_apply, neg_div, EReal.coe_neg]
  rw [he,EReal.limsup_neg] at hneg
  have hh := congrArg Neg.neg hneg
  refine ⟨?_, le_antisymm hu hl⟩
  simpa only [neg_neg] using hh
end ProSto.Brownian
