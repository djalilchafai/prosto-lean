import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! A primitive Fourier necessary condition: vanishing characteristic functions
cannot have atoms. This is derived by sinc averaging, rather than assumed as a
stable-law or desired-limit contract. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

lemma stableUniversality_sinc_scaled_tendsto (x : ℝ) (hx : x≠0) :
    Tendsto (fun n : ℕ => Real.sinc (((n : ℝ)+1)*x)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => |((n : ℝ)+1)*x|) atTop atTop := by
    have he : (fun n : ℕ => |((n : ℝ)+1)*x|)=(fun n : ℕ => ((n : ℝ)+1)*|x|) := by
      funext n
      rw [abs_mul,abs_of_pos (by positivity : 0 < (n : ℝ)+1)]
    rw [he]
    exact (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const (abs_pos.mpr hx)
  have hi : Tendsto (fun n : ℕ => 1/|((n : ℝ)+1)*x|) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hd
  apply squeeze_zero_norm (a := fun n : ℕ => 1/|((n : ℝ)+1)*x|) _ hi
  intro n
  rw [Real.sinc_of_ne_zero (mul_ne_zero (by positivity) hx),Real.norm_eq_abs,abs_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)

lemma stableUniversality_sinc_integral_atom (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ => ∫ x, Real.sinc (((n : ℝ)+1)*x) ∂μ) atTop (𝓝 (μ.real {0})) := by
  have h := tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
    (fun n => (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.sinc (((n : ℝ)+1)*x)) μ))
    (integrable_const 1) (fun n => Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs] using Real.abs_sinc_le_one (((n : ℝ)+1)*x)))
    (Eventually.of_forall (fun x => show Tendsto (fun n : ℕ => Real.sinc (((n : ℝ)+1)*x)) atTop
      (𝓝 (({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) x)) from by
      by_cases hx : x=0
      · subst x; simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
      · simpa [hx] using stableUniversality_sinc_scaled_tendsto x hx))
  simpa only [integral_indicator_const (1 : ℝ) (measurableSet_singleton (0 : ℝ)), smul_eq_mul, mul_one] using h

end ProSto.Basics
