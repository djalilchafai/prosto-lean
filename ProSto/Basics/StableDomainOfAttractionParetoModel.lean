import ProSto.Basics.StableDomainOfAttractionParetoTails
import ProSto.Basics.StableDomainOfAttractionTailHypotheses

/-! Nonvacuity from a genuine non-stable primitive Pareto law, including
`α=1` and one-sided tail balance. This proves tail hypotheses and an actual
tail normalization; it does not claim the stable CLT has yet been proved. -/
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_pareto_tail_hypotheses (α : ℝ) (hα : 0 < α) (hα2 : α < 2) :
    StableDomainOfAttractionTails (paretoMeasure 1 α) α 1 := by
  refine ⟨hα,hα2,by norm_num,le_rfl,?_,?_,?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [stableDomain_pareto_absolute_tail α hα x hx]
    exact rpow_pos_of_pos (by linarith) _
  · intro r hr
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max (1 : ℝ) (1/r))] with x hx
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hxr : 1/r ≤ x := (le_max_right _ _).trans hx
    have hrx : 1 ≤ r*x := by nlinarith [(div_le_iff₀ hr).mp hxr]
    rw [stableDomain_pareto_absolute_tail α hα (r*x) hrx,
      stableDomain_pareto_absolute_tail α hα x hx1,mul_rpow hr.le (by linarith : 0 ≤ x)]
    field_simp [(rpow_pos_of_pos (show 0 < x by linarith) (-α)).ne']
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [stableDomain_pareto_positive_tail α hα x hx,stableDomain_pareto_absolute_tail α hα x hx,
      div_self (rpow_pos_of_pos (show 0 < x by linarith) (-α)).ne']

def stableDomainParetoScale (α : ℝ) (n : ℕ) : ℝ := ((n : ℝ)+1)^(1/α)

theorem stableDomain_pareto_scale_positive (α : ℝ) (n : ℕ) :
    0 < stableDomainParetoScale α n := rpow_pos_of_pos (by positivity) _

theorem stableDomain_pareto_normalization (α : ℝ) (hα : 0 < α) :
    StableDomainOfAttractionNormalization (paretoMeasure 1 α) (stableDomainParetoScale α) := by
  refine ⟨stableDomain_pareto_scale_positive α,?_,?_⟩
  · exact (tendsto_rpow_atTop (one_div_pos.mpr hα)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  · have he (n : ℕ) : (n : ℝ)*stableDomainAbsoluteTail (paretoMeasure 1 α)
        (stableDomainParetoScale α n) = (n : ℝ)/((n : ℝ)+1) := by
      have hn : 1 ≤ stableDomainParetoScale α n := by
        unfold stableDomainParetoScale
        exact one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (one_div_pos.mpr hα).le
      rw [stableDomain_pareto_absolute_tail α hα _ hn]
      unfold stableDomainParetoScale
      rw [← rpow_mul (show 0 ≤ (n : ℝ)+1 by positivity),
        show (1/α)*(-α) = (-1 : ℝ) by field_simp,rpow_neg_one,div_eq_mul_inv]
    simp_rw [he]
    exact tendsto_natCast_div_add_atTop (1 : ℝ)

end ProSto.Basics
