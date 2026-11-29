import ProSto.Basics.StableLevyOriginalBoundaryIndexWindow

/-! The terminal boundary-window probability is derived from the actual
original marginal law, its finite index count and the tail-normalization
rate. It tends uniformly to zero as the window width is removed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_original_boundary_window_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε)
    (T : ℝ) (hT : 0 ≤ T) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,P (stableLevyOriginalFiniteWindowBadEvent X a ε n
      (stableLevyOriginalBoundaryIndexWindow n T δ)) ≤ ENNReal.ofReal (3*δ*(ε^(-α)+1)) := by
  have hrate := (tendsto_order.mp (stableLevyRareJumpProbability_rate μ h a ha ε hε)).2
    (ε^(-α)+1) (by linarith)
  have hnlarge : ∀ᶠ n : ℕ in atTop,3/δ < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually (eventually_gt_atTop _)
  filter_upwards [hrate,hnlarge] with n hn hnδ
  apply (stableLevyOriginalFiniteWindow_probability_bound P X hm μ hl a ε n _).trans
  apply ENNReal.ofReal_le_ofReal
  have hcard := stableLevyOriginalBoundaryIndexWindow_card n T δ hT hδ.le
  have h3 : 3 < (n : ℝ)*δ := (div_lt_iff₀ hδ).mp hnδ
  have hp0 : 0 ≤ (stableLevyRareJumpProbability μ a ε n : ℝ) := (stableLevyRareJumpProbability μ a ε n).property.1
  calc
    _ ≤ (3*(n : ℝ)*δ)*(stableLevyRareJumpProbability μ a ε n : ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hp0
    _ = 3*δ*((n : ℝ)*(stableLevyRareJumpProbability μ a ε n : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn.le (by positivity)

end ProSto.Basics
