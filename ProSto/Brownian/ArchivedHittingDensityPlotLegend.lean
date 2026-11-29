import ProSto.Brownian.HittingLawRemarksFullSourceTheorem

/-! The archived plot draws the curve at level three and labels it as level
five. The two densities differ throughout the archived plotting interval. -/
open Set

namespace ProSto.Brownian

theorem archived_hitting_density_legend_mismatch (t : ℝ) (ht : t ∈ Icc (1/100 : ℝ) 6) :
    brownianLevyDensityReal 5 t < brownianLevyDensityReal 3 t := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hdiv : (2/3 : ℝ) < 8 / t := (lt_div_iff₀ ht0).2 (by linarith [ht.2])
  have he : 5 < 3 * Real.exp (8/t) := by
    linarith [Real.add_one_le_exp (8/t)]
  have hsum : 8 / t + -(5:ℝ)^2/(2*t) = -(3:ℝ)^2/(2*t) := by
    field_simp
    ring
  rw [hittingLawRemarks_plotting_formula _ _ (by norm_num) ht0,
    hittingLawRemarks_plotting_formula _ _ (by norm_num) ht0]
  have hd : 0 < Real.sqrt (2*Real.pi*t^3) := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_lt_div_iff_of_pos_right hd).2
  rw [← hsum, Real.exp_add, ← mul_assoc]
  exact mul_lt_mul_of_pos_right he (Real.exp_pos _)

end ProSto.Brownian
