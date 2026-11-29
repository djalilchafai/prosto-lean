import ProSto.Basics.StableDomainOfAttractionAsymmetricParetoLaw
import ProSto.Basics.StableDomainOfAttractionParetoModel

/-! Verification of every tail-domain premise for actual asymmetric
Pareto mixtures, for every `0<α<2` and every normalized pair of nonnegative
weights. No symmetry, extra moment, or target limit is assumed. -/
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_asymmetric_pareto_tail_hypotheses (α : ℝ) (hα : 0 < α) (hα2 : α < 2)
    (p q : ℝ≥0) (hpq : p+q=1) :
    StableDomainOfAttractionTails (stableDomainAsymmetricParetoLaw α p q) α (p : ℝ) := by
  have hp1 : (p : ℝ) ≤ 1 := by
    have hh : p ≤ p+q := le_add_of_nonneg_right (bot_le : (0 : ℝ≥0) ≤ q)
    rw [hpq] at hh
    exact_mod_cast hh
  refine ⟨hα,hα2,p.prop,hp1,?_,?_,?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [stableDomain_asymmetric_pareto_absolute_tail α hα p q hpq x hx]
    exact rpow_pos_of_pos (by linarith) _
  · intro r hr
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max (1 : ℝ) (1/r))] with x hx
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hxr : 1/r ≤ x := (le_max_right _ _).trans hx
    have hrx : 1 ≤ r*x := by nlinarith [(div_le_iff₀ hr).mp hxr]
    rw [stableDomain_asymmetric_pareto_absolute_tail α hα p q hpq (r*x) hrx,
      stableDomain_asymmetric_pareto_absolute_tail α hα p q hpq x hx1,
      mul_rpow hr.le (by linarith : 0 ≤ x)]
    field_simp [(rpow_pos_of_pos (show 0 < x by linarith) (-α)).ne']
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [stableDomain_asymmetric_pareto_positive_tail α hα p q x hx,
      stableDomain_asymmetric_pareto_absolute_tail α hα p q hpq x hx]
    field_simp [(rpow_pos_of_pos (show 0 < x by linarith) (-α)).ne']

theorem stableDomain_asymmetric_pareto_normalization (α : ℝ) (hα : 0 < α)
    (p q : ℝ≥0) (hpq : p+q=1) :
    StableDomainOfAttractionNormalization (stableDomainAsymmetricParetoLaw α p q)
      (stableDomainParetoScale α) := by
  have h := stableDomain_pareto_normalization α hα
  refine ⟨h.positive,h.diverges,?_⟩
  apply h.tail_scale.congr'
  filter_upwards [h.diverges.eventually_ge_atTop (1 : ℝ)] with n hn
  rw [stableDomain_asymmetric_pareto_absolute_tail α hα p q hpq _ hn,
    stableDomain_pareto_absolute_tail α hα _ hn]

end ProSto.Basics
