import ProSto.Basics.StableLevyOriginalRareCountMoments
import ProSto.Brownian.DonskerFloorClock

/-! A derived uniform tail bound for the number of original large marks
in a fixed compact-time prefix. This controls jump counts only and is
not a supplied or asserted full trajectory-tightness conclusion. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Brownian

theorem stableLevy_original_rare_count_uniform_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε) (H : ℝ≥0)
    (K : ℕ) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop,P {ω | K < stableLevyOriginalRareCount X a ε n (donskerFloorClock n H+1) ω} ≤
      ENNReal.ofReal (((H : ℝ)+1)*(ε^(-α)+1)/(K : ℝ)) := by
  have hrate := (tendsto_order.mp (stableLevyRareJumpProbability_rate μ h a ha ε hε)).2
    (ε^(-α)+1) (by linarith)
  filter_upwards [hrate,eventually_gt_atTop (0 : ℕ)] with n hn hn0
  apply (stableLevyOriginalRareCount_probability_bound P X hm μ hi hl a ε n _ K hK).trans
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg K)
  have hfloor : (donskerFloorClock n H : ℝ) ≤ (n : ℝ)*(H : ℝ) := Nat.floor_le (by positivity)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hprefix : ((donskerFloorClock n H+1 : ℕ) : ℝ) ≤ (n : ℝ)*((H : ℝ)+1) := by
    push_cast
    nlinarith
  have hp0 : 0 ≤ (stableLevyRareJumpProbability μ a ε n : ℝ) := (stableLevyRareJumpProbability μ a ε n).property.1
  calc
    _ ≤ (stableLevyRareJumpProbability μ a ε n : ℝ)*((n : ℝ)*((H : ℝ)+1)) :=
      mul_le_mul_of_nonneg_left hprefix hp0
    _ = ((H : ℝ)+1)*((n : ℝ)*(stableLevyRareJumpProbability μ a ε n : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn.le (by positivity)

end ProSto.Basics
