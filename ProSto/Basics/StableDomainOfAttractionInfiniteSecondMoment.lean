import ProSto.Basics.StableDomainOfAttractionTailSquareGrowth
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space

/-! Genuine infinite second moments are consequences of the original
tail-domain assumptions with alpha below two, not extra premises. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_square_tail_bound_of_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (fun y : ℝ => y^2) μ) (x : ℝ) (hx : 0 ≤ x) :
    x^2*stableDomainAbsoluteTail μ x ≤ ∫ y, y^2 ∂μ := by
  let B : ℝ → ℝ := {y : ℝ | x < |y|}.indicator (fun _ => x^2)
  have hB : Integrable B μ := (integrable_const (x^2)).indicator (by measurability)
  have hb (y : ℝ) : B y ≤ y^2 := by
    by_cases hy : x < |y|
    · have hm : y ∈ {z : ℝ | x < |z|} := hy
      rw [show B y = x^2 from Set.indicator_of_mem hm _]
      nlinarith [sq_abs y,abs_nonneg y]
    · rw [show B y = 0 from Set.indicator_of_notMem (show y ∉ {z : ℝ | x < |z|} from hy) _]
      exact sq_nonneg y
  have hh := integral_mono hB hi hb
  have he : (∫ y, B y ∂μ) = x^2*stableDomainAbsoluteTail μ x := by
    change (∫ y, {z : ℝ | x < |z|}.indicator (fun _ : ℝ => x^2) y ∂μ) = _
    rw [integral_indicator_const (x^2) (by measurability)]
    change μ.real {z : ℝ | x < |z|}*x^2 = _
    unfold stableDomainAbsoluteTail
    ring
  rw [he] at hh
  exact hh

theorem stableDomain_not_integrable_square (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) :
    ¬ Integrable (fun x : ℝ => x^2) μ := by
  intro hi
  obtain ⟨x,hx,hbig⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((stableDomain_tail_square_growth μ h).eventually_ge_atTop ((∫ y, y^2 ∂μ)+1))).exists
  have hb := stableDomain_square_tail_bound_of_integrable μ hi x hx
  linarith

theorem stableDomain_infinite_second_moment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) :
    (∫⁻ x : ℝ, ENNReal.ofReal (x^2) ∂μ) = ⊤ := by
  by_contra hn
  apply stableDomain_not_integrable_square μ h
  refine ⟨(by fun_prop),?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x : ℝ => sq_nonneg x))).mpr
  exact lt_top_iff_ne_top.mpr hn

theorem stableDomain_not_memLp_two (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) : ¬MemLp (id : ℝ → ℝ) 2 μ := by
  intro hL
  exact stableDomain_not_integrable_square μ h hL.integrable_sq

end ProSto.Basics
