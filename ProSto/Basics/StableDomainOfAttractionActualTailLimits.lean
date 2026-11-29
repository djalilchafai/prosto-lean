import ProSto.Basics.StableDomainOfAttractionDyadicTailBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual original-law tails tend to zero. In a regularly varying tail
domain they are strictly positive at every finite point; both properties
are needed to construct a normalization without a quantile contract. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomainAbsoluteTail_tendsto_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (stableDomainAbsoluteTail μ) atTop (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun R => {x : ℝ | R < |x|}.indicator (fun _ => 1)
  have hm (R : ℝ) : AEStronglyMeasurable (F R) μ := by
    exact (measurable_const.indicator (by measurability)).aestronglyMeasurable
  have hb (R : ℝ) : ∀ᵐ x ∂μ, ‖F R x‖ ≤ (1 : ℝ) := by
    filter_upwards [] with x
    dsimp only [F]
    simp only [Set.indicator_apply]
    split_ifs <;> norm_num
  have hl : ∀ᵐ x ∂μ, Tendsto (fun R => F R x) atTop (𝓝 0) := by
    filter_upwards [] with x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop |x|] with R hR
    exact (Set.indicator_of_notMem (show x ∉ {y : ℝ | R < |y|} from not_lt.mpr hR) _).symm
  have hh := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
    (Eventually.of_forall hm) (Eventually.of_forall hb) (integrable_const 1) hl
  have he (R : ℝ) : (∫ x, F R x ∂μ) = stableDomainAbsoluteTail μ R := by
    change (∫ x, {y : ℝ | R < |y|}.indicator (fun _ : ℝ => 1) x ∂μ) = _
    rw [integral_indicator_const (1 : ℝ) (by measurability)]
    simp only [smul_eq_mul,mul_one]
    rfl
  simpa only [he,integral_zero] using hh

theorem stableDomainAbsoluteTail_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (R : ℝ) :
    0 < stableDomainAbsoluteTail μ R := by
  obtain ⟨x,hx,hpos⟩ := (eventually_ge_atTop R |>.and h.absolute_tail_pos).exists
  exact hpos.trans_le (stableDomainAbsoluteTail_antitone μ hx)

end ProSto.Basics
